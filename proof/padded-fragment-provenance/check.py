"""Verify recipient routing, returned byte provenance and failed-ticket continuation."""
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
RELAY = PROOF / "multiplexed-session-relay"
CONTROLS = [
    ("erase_post_fault_public_row","continued","visible","history:s.history.push(h::row(signal,p))","history:s.history"),
    ("accept_wrong_continuation_route","continued","stale","actual.route==binding && ",""),
    ("accept_stale_epoch","fragments","receive","a.epoch!=want.epoch || ",""),
    ("erase_direction_check","fragments","receive"," || a.to_service!=want.to_service",""),
    ("admit_future_public_origin","fragments","annotated_byte","Source::Saved(i)=>0<=i<w","Source::Saved(i)=>0<=i<t.len()"),
    ("lose_earliest_mismatch","fragments","first","i=actual.len()-1;","i=0int;"),
    ("use_wrong_saved_byte","fragments","accepted","Part::Earlier(j)=>v[j]","Part::Earlier(j)=>0u8"),
    ("erase_failed_ticket","demand","advance","}else{self.faulted=true;}","}else{}"),
]


def stage(work,native):
    lib,paths=runpy.run_path(str(PARENT/"check.py"))["stage"](work,native)
    runpy.run_path(str(RELAY/"stage.py"))["extend"](lib)
    source=HERE/"fragments.rs"
    shutil.copyfile(source,lib.with_name(source.name))
    extra=HERE/"continued.rs"
    shutil.copyfile(extra,lib.with_name(extra.name))
    with lib.open("a") as out:
        out.write("pub use confined_boundary::effects; pub mod fragments; pub mod continued;\n")
    return lib,[*paths,RELAY/"stage.py",RELAY/"relay.rs",source,extra]

def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    native = rank["load"]("native",rank["ROSTER_BUILD"])
    driver = rank["load"]("driver",rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](verus)
    sha = rank["sha"]
    receipt = PARENT / "evidence.json"
    pins = json.loads(receipt.read_bytes())["inputs_sha256"]
    relay_receipt=RELAY/"evidence.json"
    for name,digest in json.loads(relay_receipt.read_bytes())["inputs_sha256"].items():
        if pins.setdefault(name,digest)!=digest:
            raise ValueError(f"inconsistent relay source {name}")
    for file in [receipt,relay_receipt,RELAY/"stage.py",RELAY/"relay.rs",HERE/"check.py",HERE/"fragments.rs",HERE/"continued.rs"]:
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
    return {"verified":{"boundary":n,**closure["verified"],"fragment_provenance_and_imports":count},"rejected":rejected,
            "strict_flags":["--no-cheating","--compile"],"inputs_sha256":pins,"toolchain":toolchain}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(directory)),indent=2,sort_keys=True))
