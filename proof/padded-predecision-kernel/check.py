"""Verify the finite common-kernel inequality and its instantiation on complete stopped vote marginals."""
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
EXISTING = PROOF / "padded-request-presence-test"
OVERLAP = PROOF / "ideal-attestation/header_overlap.rs"
CONTROLS = [
    ("omit_view_variation", "kernel", "margins", "let tv_cost=n*tv::excess_sum(p,q,p);", "let tv_cost=0nat;"),
    ("use_different_second_arm_vote", "kernel", "data_processing",
     "let right=kernel(q,coins,vote)*a;\n        gap(left,right)", "let right=kernel(q,coins,|v:V,c:C|!vote(v,c))*a;\n        gap(left,right)"),
    ("drop_original_right_accepts", "marginals", "complete_votes", "t.actual_right)*w*n;", "false)*w*n;"),
]


def stage(work,native):
    lib,paths=runpy.run_path(str(PARENT/"check.py"))["stage"](work,native)
    inputs=[EXISTING/"presence.rs",OVERLAP,HERE/"kernel.rs",HERE/"marginals.rs"]
    with lib.open("a") as out:
        for path in inputs:
            shutil.copyfile(path,lib.with_name(path.name))
            out.write("pub mod "+path.stem+";\n")
    return lib,[*paths,*inputs]



def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    native = rank["load"]("native",rank["ROSTER_BUILD"])
    driver = rank["load"]("driver",rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](verus)
    sha = rank["sha"]
    receipt = EXISTING / "evidence.json"
    pins = json.loads(receipt.read_bytes())["inputs_sha256"]
    overlap_receipt=OVERLAP.with_name("header_overlap_evidence.json")
    for name,digest in json.loads(overlap_receipt.read_bytes())["inputs_sha256"].items():
        if pins.setdefault(name,digest)!=digest:
            raise ValueError(f"inconsistent predecessor input {name}")
    for file in [receipt,overlap_receipt,HERE / "check.py",HERE/"kernel.rs",HERE/"marginals.rs"]:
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
    return {"verified":{"boundary":n,**closure["verified"],"kernel_and_complete_marginals":count},"rejected":rejected,
            "strict_flags":["--no-cheating","--compile"],"inputs_sha256":pins,"toolchain":toolchain}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(directory)),indent=2,sort_keys=True))
