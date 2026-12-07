"""Check the reached byte-versus-absence test and its simultaneous probability bound."""
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PARENT = PROOF / "padded-interleaved-application"
CONTROLS = [
    ("accept_same_token_count","example","82,49,0,0,0,0]","82,49,0,0,0,1]"),
    ("read_response_instead_of_request","probe","k.phase==3","k.phase==4"),
    ("stop_before_the_visible_read","two_steps","let run=m::run(cs,driver,state,2)","let run=m::run(cs,driver,state,1)"),
    ("omit_earlier_public_evidence","margins","r.left!=r.right)+dl+dr","false)+dl+dr"),
]


def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    native = rank["load"]("native",rank["ROSTER_BUILD"])
    driver = rank["load"]("driver",rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](verus)
    sha = rank["sha"]
    receipt = PARENT / "evidence.json"
    pins = json.loads(receipt.read_bytes())["inputs_sha256"]
    for file in [receipt,HERE / "check.py",HERE / "presence.rs"]:
        pins[str(file.relative_to(ROOT))] = sha(file)
    def validate():
        for name,digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed input {name}")
    validate()
    boundary,n = driver.boundary(work,verus)
    roster,closure = native.exports(work,boundary,verus)
    with native.checkout_reads() as reads:
        lib,paths = runpy.run_path(str(PARENT / "check.py"))["stage"](work,native.__dict__)
    for file in set(paths) | reads:
        if file.is_file() and pins.get(str(file.relative_to(ROOT))) != sha(file):
            raise ValueError(f"unqualified stage dependency {file}")
    target = lib.with_name("presence.rs")
    shutil.copyfile(HERE / "presence.rs",target)
    with lib.open("a") as stream:
        stream.write("pub mod presence;\n")
    flags = rank["flags"](verus,boundary,roster)
    count = driver.strict([*flags,"--no-cheating","--compile",lib],work)
    original = target.read_text()
    rejected = []
    for label,fn,old,new in CONTROLS:
        if original.count(old)!=1:
            raise ValueError(f"changed anchor {label}")
        target.write_text(original.replace(old,new))
        try:
            code,out = driver.run([*flags,"--verify-only-module","presence","--verify-function",fn,lib],work)
        finally:
            target.write_text(original)
        failure = re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied)",out,re.M)
        if code!=1 or not failure or re.search(r"^error\[E|resource limit|timed out|internal error",out,re.I|re.M):
            raise ValueError(f"{label}: {out[-4000:]}")
        rejected.append({"mutation":label,"target":fn,"error":failure[1]})
    validate()
    for name,digest in closure["inputs_sha256"].items():
        if pins.get(name)!=digest:
            raise ValueError(f"changed native dependency {name}")
    return {"verified":{"boundary":n,**closure["verified"],"request_presence":count},"rejected":rejected,
            "strict_flags":["--no-cheating","--compile"],"inputs_sha256":pins,"toolchain":toolchain}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(directory)),indent=2,sort_keys=True))
