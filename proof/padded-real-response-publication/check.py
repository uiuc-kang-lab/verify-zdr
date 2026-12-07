"""Rebuild the native service and the interleaved application, including their publication join."""
import json
import os
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PARENT = PROOF / "padded-active-request-origin/evidence.json"
CONTROLS = [
    ("compare_alternate_operand","unique","ensures p==s.operand(true)","ensures p==s.operand(false)"),
    ("skip_response_flush","run","if effects::write_frame(io,&wire[4..],wire.len()-4).is_err(){return Outcome::Stopped;}",""),
    ("publish_at_other_address","run","Published{owner,opened","Published{owner:(owner.1,owner.0,owner.2),opened"),
    ("install_wrong_response_key","installed","&& keys.1==p.key()","&& keys.0==p.key()"),
]


def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](verus)
    driver = rank["load"]("boundary", rank["BOUNDARY_CHECK"])
    native = rank["load"]("native", rank["ROSTER_BUILD"])
    stage = runpy.run_path(str(HERE / "stage.py"))
    sha = rank["sha"]
    pins = json.loads(PARENT.read_bytes())["inputs_sha256"]
    for path in [PARENT,HERE / "stage.py",HERE / "source.rs",HERE / "check.py"]:
        pins[str(path.relative_to(ROOT))] = sha(path)

    def validate():
        for key, value in pins.items():
            if sha(ROOT / key) != value:
                raise ValueError(f"changed source {key}")

    validate()
    boundary, boundary_count = driver.boundary(work,verus)
    roster, closure = native.exports(work,boundary,verus)
    with native.checkout_reads() as reads:
        endpoint = stage["endpoint"](work)
        app = stage["application"](work / "application",native.__dict__)
    for path in reads:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unqualified staging read {path}")
    flags = rank["flags"](verus,boundary,roster)
    endpoint_count = driver.strict([*flags,"--crate-name","endpoint_origin","--crate-type","rlib","--export",
                                  work / "endpoint.vir","--compile","--no-cheating",endpoint],work)
    flags += ["--extern",f"endpoint_origin={work}/libendpoint_origin.rlib","--import",f"endpoint_origin={work}/endpoint.vir"]
    count = driver.strict([*flags,"--no-cheating","--compile",app],app.parent)
    path = app.with_name("response_source.rs")
    original = path.read_text()
    rejected = []
    for name,fn,before,after in CONTROLS:
        if original.count(before) != 1:
            raise ValueError(f"changed mutation anchor {name}")
        path.write_text(original.replace(before,after))
        try:
            code,out = driver.run([*flags,"--verify-only-module","response_source","--verify-function",fn,app],app.parent)
        finally:
            path.write_text(original)
        error = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)",out,re.M)
        if code != 1 or not error or re.search(r"^error\[E|resource limit|timed out|internal error",out,re.I|re.M):
            raise ValueError(f"{name}: {out[-3500:]}")
        rejected.append({"mutation":name,"target":fn,"error":error[1]})
    validate()
    for key,value in closure["inputs_sha256"].items():
        if pins.get(key) != value:
            raise ValueError(f"unqualified native dependency {key}")
    return {"verified":{"boundary":boundary_count,**closure["verified"],"endpoints":endpoint_count,
                        "real_response_application":count},"strict_flags":["--no-cheating","--compile"],
            "rejected":rejected,"inputs_sha256":pins,"toolchain":toolchain}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(directory)),indent=2,sort_keys=True))
