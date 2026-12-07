"""Verify the rich public-dispatch vote on complete retry, participant and setup populations."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
RANK = PROOF / "padded-rank-joint-law/check.py"
CONTROLS=[
    ("force_zero_vote_on_exhausted_tapes","dispatch_population.rs","dispatch_population","partition",
     "|_:bool,t:f::Tape|w::value(vote(t))","|ok:bool,t:f::Tape|if ok{w::value(vote(t))}else{0nat}"),
    ("erase_public_dispatch_disagreement","dispatch_population.rs","dispatch_population","conditional",
     "d*(k*gap+cost)","d*cost"),
    ("ignore_exhausted_rich_vote","dispatch_population.rs","dispatch_population","conditional",
     "d*(k*gap+cost)","d*(k*gap)"),
    ("reuse_one_candidate_coin_sequence","dispatch_population.rs","dispatch_population","participant",
     "|cs:Seq<x::Bytes>|f(cs).ideal","|cs:Seq<x::Bytes>|f(seq![]).ideal"),
    ("replace_censored_outer_setup_with_zero_votes","dispatch_population.rs","dispatch_population","application",
     "c::Setup::Stopped(_)=>c::cases::<N,D,_,_,_,_,_,_,_>(s,c,choice,d)",
     "c::Setup::Stopped(_)=>outer::Counts{tapes:0,real:0,ideal:0,fee:0}"),
]

def imports(work, focus=None):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("boundary_driver",rank["BOUNDARY_CHECK"])
    native = rank["load"]("native_roster",rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    if focus:
        boundary, roster = map(Path,focus)
        identity, count, closure = None, None, None
    else:
        identity = rank["tools_identity"](verus)
        boundary,count = driver.boundary(work,verus)
        roster,closure = native.exports(work,boundary,verus)
    return rank, driver, native, verus, boundary, roster, identity, count, closure


def verify(work, prepared, focus=False):
    rank, driver, native, verus, boundary, roster, identity, count, closure = prepared
    sha = rank["sha"]
    with native.checkout_reads() as reads:
        lib,paths = runpy.run_path(str(HERE/"stage.py"))["stage"](work,vars(native))
    flags = [verus,"--edition=2021","--crate-type","lib","--num-threads","4","--rlimit","45","--triggers-mode","silent",
             *native.import_flags(roster,boundary)]
    pins = {}
    if not focus:
        for receipt in [PROOF/name/"evidence.json" for name in ("padded-dynamic-emission","padded-all-tape-controller")]:
            for path,digest in json.loads(receipt.read_bytes())["inputs_sha256"].items():
                if pins.setdefault(path,digest)!=digest:
                    raise ValueError(f"conflicting predecessor input: {path}")
            pins[str(receipt.relative_to(ROOT))] = sha(receipt)
        for path,digest in closure["inputs_sha256"].items():
            if pins.setdefault(path,digest)!=digest:
                raise ValueError(f"conflicting fresh import: {path}")
    for path in [*reads,*paths,HERE/"check.py",HERE/"stage.py"]:
        if path.is_file():
            key=str(path.relative_to(ROOT))
            if key in pins and pins[key]!=sha(path):
                raise ValueError(f"predecessor input changed: {key}")
            pins[key]=sha(path)
    if focus:
        code,out=driver.run([*flags,"--verify-only-module",os.environ.get("ZDR_FOCUS_MODULE","dispatch_population"),lib],work)
        if code:raise ValueError(out[-12000:])
        return out.strip()
    total = driver.strict([*flags,"--no-cheating","--compile",lib],work)
    rejected = []
    for label,file,module,fn,old,new in CONTROLS:
        path = lib.with_name(file)
        original=path.read_text()
        if original.count(old)!=1:
            raise ValueError(f"changed mutation anchor: {label}")
        path.write_text(original.replace(old,new))
        try:
            code,output=driver.run([*flags,"--verify-only-module",module,"--verify-function",fn,lib],work)
        finally:
            path.write_text(original)
        error=re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied|requires not satisfied)",output,re.M)
        if code!=1 or not error or re.search(r"^error\[E|resource limit|timed out|internal error",output,re.M|re.I):
            raise ValueError(f"{label}: {output[-3300:]}")
        rejected.append({"mutation":label,"target":module+"::"+fn,"error":error[1]})
    changed=[key for key,value in pins.items() if sha(ROOT/key)!=value]
    if changed:
        raise ValueError(f"source changed during verification: {changed}")
    return {"verified":{"boundary":count,**closure["verified"],"dynamic_dispatch_population":total},
            "toolchain":identity,"inputs_sha256":pins,"staged_endpoint_sha256":{str(p.relative_to(lib.parent)):sha(p) for p in lib.parent.rglob("*.rs")},
            "fresh_exports_sha256":{**closure["exports_sha256"],**{n:sha(boundary/n) for n in ("confined_boundary.vir","libconfined_boundary.rlib")}},
            "strict_flags":["--no-cheating","--compile"],"semantic_controls":rejected}


if __name__=="__main__":
    args=argparse.ArgumentParser()
    args.add_argument("--focus",nargs=2,metavar=("BOUNDARY","ROSTER"))
    with tempfile.TemporaryDirectory(prefix="dispatch-population-") as tmp:
        focus = args.parse_args().focus
        work = Path(tmp)
        print(json.dumps(verify(work, imports(work, focus), bool(focus)), indent=2, sort_keys=True))
