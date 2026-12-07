"""Verify the frame-derived raw return driver and addressed native step comparison."""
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
PARENT = PROOF / "padded-raw-history"
CONTROLS = [
    ("take_the_request_from_an_unrelated_socket","raw_driver","provenance",
     "m::Event::Sent(j,d,f)=>bank.insert((j,match d", "m::Event::Sent(j,d,f)=>bank.insert((j+1,match d"),
    ("discard_finish_private_replies","raw_driver","completed",
     "history:s.history.push(h::ordinary(signal,r,private)),core:n.0", "history:s.history.push(h::ordinary(signal,r,seq![])),core:n.0"),
    ("return_a_different_frame_prefix","raw_driver","payload", "bytes.subrange(cut as int,cut+n)", "bytes.subrange(0,n as int)"),
    ("discard_a_physical_row","raw_driver","adaptive", "history:s.history.push(h::row(signal,physical))", "history:s.history"),
    ("omit_a_mismatched_return","raw_driver","source", "b@!=frame.subrange(cut as int,cut as int+b.len())", "false"),
]
def stage(work,native):
    lib,paths=runpy.run_path(str(PARENT/"check.py"))["stage"](work,native)
    path=HERE/"driver.rs"
    shutil.copyfile(path,lib.with_name("raw_driver.rs"))
    with lib.open("a") as out: out.write("pub mod raw_driver;\n")
    return lib,[*paths,path]

def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    native = rank["load"]("native",rank["ROSTER_BUILD"])
    driver = rank["load"]("driver",rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](verus)
    sha = rank["sha"]
    receipt = PARENT / "evidence.json"
    if os.environ.get("RAW_FOCUS"):
        lib,_ = stage(work,native.__dict__)
        flags = rank["flags"](verus,Path("/tmp/vm2-boundary"),Path("/tmp/cutoff-native/roster"))
        code,log=driver.run([*flags,"--verify-only-module","raw_driver",lib],work)
        if code: raise ValueError(log[-12000:])
        return log
    pins = json.loads(receipt.read_bytes())["inputs_sha256"]
    for file in [receipt,HERE/"check.py",HERE/"driver.rs"]:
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
    return {"verified":{"boundary":n,**closure["verified"],"raw_driver_and_imports":count},"rejected":rejected,
            "strict_flags":["--no-cheating","--compile"],"inputs_sha256":pins,"toolchain":toolchain}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(directory)),indent=2,sort_keys=True))
