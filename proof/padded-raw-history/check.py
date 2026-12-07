"""Verify the byte-aware application observer, its finite runs, private replies and work."""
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
PARENT = PROOF / "padded-original-demand"
CONTROLS = [
    ("mislabel_source_eof_as_interrupted","raw_source","read",
     "Physical{ticket,cut,demand,returned}","Physical{ticket,cut,demand,returned:match returned { d::RawRow::Eof=>d::RawRow::Interrupted,r=>r }}"),
    ("erase_physical_cut", "raw_history", "reached", "ticket:j,cut,demand,returned:r","ticket:j,cut:0,demand,returned:r"),
    ("forge_private_output_on_raw_receive","raw_history","reached",
     "public:Event::Physical(p),private:seq![]","public:Event::Physical(p),private:seq![g::PrivateReply{address:(0,0),reply:g::Reply::Closed}]"),
    ("drop_completed_private_replies","raw_history","delivered","ordinary(signal,t.1,t.2)","ordinary(signal,t.1,seq![])"),
    ("suppress_byte_aware_stop","raw_history","adaptive","b[0]==marker));","b[0]!=marker));"),
    ("erase_callback_work","raw_history","priced","v.1+decisions(z,h)+accounting(h)","v.1+accounting(h)"),
    ("ignore_selected_stop","raw_experiment","adaptive_stop","else if h::turn(p.observer,s.history).0.is_none()","else if false"),
]


def stage(work,native):
    lib,paths=runpy.run_path(str(PARENT/"check.py"))["stage"](work,native)
    files={"raw_history":HERE/"history.rs","raw_experiment":HERE/"experiment.rs","raw_source":HERE/"source.rs"}
    with lib.open("a") as out:
        for module,path in files.items():
            shutil.copyfile(path,lib.with_name(module+".rs"))
            out.write("pub mod "+module+";\n")
    return lib,[*paths,*files.values()]

def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    native = rank["load"]("native",rank["ROSTER_BUILD"])
    driver = rank["load"]("driver",rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](verus)
    sha = rank["sha"]
    receipt = PARENT / "evidence.json"
    pins = json.loads(receipt.read_bytes())["inputs_sha256"]
    for file in [receipt,HERE/"check.py",HERE/"history.rs",HERE/"experiment.rs",HERE/"source.rs"]:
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
    return {"verified":{"boundary":n,**closure["verified"],"rich_history_and_imports":count},"rejected":rejected,
            "strict_flags":["--no-cheating","--compile"],"inputs_sha256":pins,"toolchain":toolchain}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(directory)),indent=2,sort_keys=True))
