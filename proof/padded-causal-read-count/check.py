"""Verify byte-free issue and return notifications on the original checked read."""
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
PARENT = PROOF / "padded-raw-return-driver"
CONTROLS = [
    ("change_interrupted_return","sender","respond","Step::Interrupted=>RawRow::Interrupted","Step::Interrupted=>RawRow::Failed"),
    ("copy_previous_frame_prefix","sender","respond","driver::copy(frame,cut,count)","driver::copy(frame,0,count)"),
    ("reuse_return_before_current_issue","disclosure","pending","decode(k,at,n,prefix.last())","decode(k,at,n,if prefix.len()>1{prefix[prefix.len()-2]}else{prefix.last()})"),
    ("silence_wrong_payload","disclosure","reached","if r is Bytes && after.failed()","if false && r is Bytes && after.failed()"),
    ("predict_return_at_issue","demand","monitored_receive","listener.notice(ReadNotice::Issue(k,cut,ask));","listener.notice(ReadNotice::Return(k,cut,ask,Step::Progress(ask)));"),
    ("misclassify_eof","demand","monitored_receive","RawRow::Eof=>Step::Progress(0),\n                    RawRow::Interrupted","RawRow::Eof=>Step::Failed,\n                    RawRow::Interrupted"),
]


def stage(work,native):
    lib,paths=runpy.run_path(str(PARENT/"check.py"))["stage"](work,native)
    source=HERE/"monitor.rs"
    with lib.with_name("demand.rs").open("a") as out:
        out.write(source.read_text())
    added = [HERE/"disclosure.rs", HERE/"sender.rs"]
    with lib.open("a") as out:
        for path in added:
            shutil.copyfile(path, lib.with_name(path.name))
            out.write(f"pub mod {path.stem};\n")
    return lib,[*paths,source,*added]


def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    native = rank["load"]("native",rank["ROSTER_BUILD"])
    driver = rank["load"]("driver",rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](verus)
    sha = rank["sha"]
    receipt = PARENT / "evidence.json"
    pins = json.loads(receipt.read_bytes())["inputs_sha256"]
    for file in [receipt,HERE/"check.py",HERE/"monitor.rs",HERE/"disclosure.rs",HERE/"sender.rs"]:
        pins[str(file.relative_to(ROOT))] = sha(file)
    def validate():
        for name,digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed input {name}")
    validate()
    boundary,n = driver.boundary(work,verus)
    roster,closure = native.exports(work,boundary,verus)
    with native.checkout_reads() as reads:
        lib,paths = stage(work,native.__dict__)
    for file in set(paths) | reads:
        if file.is_file() and pins.get(str(file.relative_to(ROOT))) != sha(file):
            raise ValueError(f"unqualified stage dependency {file}")
    flags = rank["flags"](verus,boundary,roster)
    count = driver.strict([*flags,"--no-cheating","--compile",lib],work)
    rejected = []
    for label,module,fn,old,new in CONTROLS:
        target=lib.with_name(module+".rs")
        original=target.read_text()
        if original.count(old)!=1:
            raise ValueError(f"changed anchor {label}")
        target.write_text(original.replace(old,new))
        try:
            code,out = driver.run([*flags,"--verify-only-module",module,"--verify-function",fn,lib],work)
        finally:
            target.write_text(original)
        failure = re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied|requires not satisfied)",out,re.M)
        if code!=1 or not failure or re.search(r"^error\[E|resource limit|timed out|internal error",out,re.I|re.M):
            raise ValueError(f"{label}: {out[-4000:]}")
        rejected.append({"mutation":label,"target":module+"::"+fn,"error":failure[1]})
    validate()
    for name,digest in closure["inputs_sha256"].items():
        if pins.get(name)!=digest:
            raise ValueError(f"changed native dependency {name}")
    return {"verified":{"boundary":n,**closure["verified"],"monitor_and_imports":count},"rejected":rejected,
            "strict_flags":["--no-cheating","--compile"],"inputs_sha256":pins,"toolchain":toolchain}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(directory)),indent=2,sort_keys=True))
