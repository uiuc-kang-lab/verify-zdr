"""Rebuild the public-fragment packet driver and verify its source and fee joins."""
from pathlib import Path
import json
import os
import re
import runpy
import shutil
import tempfile

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
ROOT=PROOF.parent
ORDINARY=PROOF/"padded-raw-ordinary"
RELAY=PROOF/"multiplexed-session-relay"
FRAG=PROOF/"padded-fragment-provenance"
FILES={"fragments":FRAG/"fragments.rs","continued":FRAG/"continued.rs","exterior":PROOF/"padded-raw-exterior/exterior.rs",
       "public_fragments":HERE/"driver.rs","public_fragment_source":HERE/"bridge.rs","native_fragments":HERE/"source.rs","raw_application":PROOF/"padded-raw-application/join.rs"}
CONTROLS=[
    ("release_failed_finish","public_fragment_source","retired","if aligned(p,s,k) && e is Local{idle(s,h::turn(r::lift(p.observer),t.history).1)}else{invalid(s)}","original::<D,_,_,_,_>(p,s,e)","public_fragments"),
    ("accept_foreign_route","public_fragments","wrong_route","l.route==c.route && c.demand>0","c.demand>0"),
    ("drop_unconsumed_public_bytes","public_fragment_source","fifo_payload","l.queued+f::selected(archive(history),c.offered).take(c.accepted as int)","f::selected(archive(history),c.offered).take(c.accepted as int)","public_fragments"),
    ("replace_native_bytes_by_empty","native_fragments","canonical_bytes","r::vector(a@).unwrap()","r::vector(seq![]).unwrap()"),
    ("lose_original_row_weight","raw_application::relay_fee","application","e::cost(a,v)*ar+e::cost(b,w)*al","e::cost(b,w)*al"),
    ("charge_a_mismatch_as_whole_run_failure","public_fragment_source","received","Some(v)=>issue(s,k,signal,c,v)","Some(v)=>if matched(s,k,v){issue(s,k,signal,c,v)}else{invalid(s)}","public_fragments"),
    ("use_fifo_suffix_instead_of_prefix","public_fragment_source","fifo_payload","q.take(n as int)","q.skip(n as int)","public_fragments"),
]

def stage(work,native):
    lib,paths=runpy.run_path(str(ORDINARY/"check.py"))["stage"](work,native)
    runpy.run_path(str(RELAY/"stage.py"))["extend"](lib)
    with lib.open("a") as out:
        out.write("pub use confined_boundary::effects;\n")
        for module,path in FILES.items():
            shutil.copyfile(path,lib.with_name(module+".rs"));out.write("pub mod "+module+";\n")
    sub=lib.with_name("raw_application");sub.mkdir()
    shutil.copyfile(HERE/"fee.rs",sub/"relay_fee.rs")
    with lib.with_name("raw_application.rs").open("a") as out:out.write("\npub mod relay_fee;\n")
    return lib,[*paths,HERE/"fee.rs",ORDINARY/"check.py",RELAY/"stage.py",RELAY/"relay.rs",*FILES.values()]

def check(work):
    rank=runpy.run_path(str(PROOF/"padded-rank-joint-law/check.py"))
    native=rank["load"]("native",rank["ROSTER_BUILD"]);driver=rank["load"]("driver",rank["BOUNDARY_CHECK"])
    verus=Path(os.environ["ZDR_VERUS"]).resolve()
    if focus:=os.getenv("FRAGMENT_FOCUS"):
        lib,_=stage(work,vars(native));flags=rank["flags"](verus,Path("/tmp/vm2-boundary"),Path("/tmp/cutoff-native/roster"))
        code,log=driver.run([*flags,"--verify-only-module",focus,lib],work)
        if code:raise ValueError(log[-12000:])
        return log
    identity=rank["tools_identity"](verus);boundary,n=driver.boundary(work,verus)
    roster,closure=native.exports(work,boundary,verus)
    with native.checkout_reads() as reads:
        lib,paths=stage(work,vars(native))
    sha=rank["sha"];pins=dict(closure["inputs_sha256"])
    for receipt in [FRAG/"evidence.json",ORDINARY/"evidence.json",PROOF/"padded-raw-exterior/evidence.json",PROOF/"padded-raw-application/evidence.json"]:
        for key,value in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if pins.setdefault(key,value)!=value:raise ValueError(f"drift {key}")
        paths.append(receipt)
    for path in [*paths,*reads,HERE/"check.py"]:
        if path.is_file():
            key=str(path.relative_to(ROOT));digest=sha(path)
            if pins.setdefault(key,digest)!=digest:raise ValueError(f"drift {key}")
    flags=rank["flags"](verus,boundary,roster)
    joined=driver.strict([*flags,"--no-cheating","--compile",lib],work)
    rejected=[]
    for label,module,func,old,new,*other in CONTROLS:
        path=(lib.parent/Path(*(other[0] if other else module).split("::"))).with_suffix(".rs");clean=path.read_text()
        if clean.count(old)!=1:raise ValueError(label)
        path.write_text(clean.replace(old,new))
        try:code,log=driver.run([*flags,"--verify-only-module",module,"--verify-function",func,lib],work)
        finally:path.write_text(clean)
        why=re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied)",log,re.M)
        if code!=1 or not why or re.search(r"^error\[E|resource limit|timed out|internal error",log,re.I|re.M):raise ValueError(label+"\n"+log[-4000:])
        rejected.append({"mutation":label,"target":module+"::"+func,"error":why[1]})
    for key,value in pins.items():
        if sha(ROOT/key)!=value:raise ValueError(f"changed {key}")
    return {"verified":{"boundary":n,**closure["verified"],"public_fragment_application":joined},"rejected":rejected,
            "inputs_sha256":pins,"strict_flags":["--no-cheating","--compile"],"toolchain":identity}

if __name__=="__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(work)),indent=2,sort_keys=True))
