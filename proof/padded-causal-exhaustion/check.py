"""Verify the measured first exhaustion, prefix-limited boot and full-population bound."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
RANK = PROOF / "padded-rank-joint-law/check.py"
CONTROLS = [
    ("drop_accepted_attempt","exhaustion.rs","exhaustion","draw","count:k+1","count:k"),
    ("continue_past_context_exhaustion","exhaustion.rs","exhaustion","drive","if !c.accepted {proof","if false {proof"),
    ("probe_skipped_key_words","exhaustion.rs","exhaustion","causal","if !c.accepted{stop(c)}",
     "if !c.accepted{push(mark(Side::Key,rows::width(p),y),stop(c))}"),
    ("restore_dirty_actor_state","failed.rs","failed","prepare","((platform,(backend,a::initial(c))),coins)",
     "((platform,(backend,a::Local{work:seq![crate::mixed::Op::Query],..a::initial(c)})),coins)"),
    ("choose_continuation_from_unread_word","failed.rs","failed","stopped","|t:stops::Tape|initialize(platform,c,x,e::scan(ws,t,0))",
     "|t:stops::Tape|if t.len()>0 && t[0].1.len()>0 && t[0].1.last()==0 {from_notice(platform,c,x,None)}else{initialize(platform,c,x,e::scan(ws,t,0))}"),
    ("charge_failure_on_complete_rows","failed.rs","failed","gates",
     "if failure(e::scan(ws,t,0)).is_some() && vote(t){1nat}else{0nat}),",
     "if vote(t){1nat}else{0nat}),"),
]


def check(work, focus=None):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("boundary_driver",rank["BOUNDARY_CHECK"])
    native = rank["load"]("native_roster",rank["ROSTER_BUILD"])
    sha = rank["sha"]
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    if focus:
        boundary, roster = map(Path,focus)
    else:
        identity = rank["tools_identity"](verus)
        boundary,count = driver.boundary(work,verus)
        roster,closure = native.exports(work,boundary,verus)
    with native.checkout_reads() as reads:
        lib,paths = runpy.run_path(str(HERE/"stage.py"))["stage"](work,vars(native))
    flags = [verus,"--edition=2021","--crate-type","lib","--num-threads","4","--rlimit","45","--triggers-mode","silent",
             *native.import_flags(roster,boundary)]
    pins = {}
    if not focus:
        for receipt in [PROOF/name/"evidence.json" for name in ("padded-mixed-wait-application","padded-retry-selector")]:
            pins.update(json.loads(receipt.read_bytes())["inputs_sha256"])
            pins[str(receipt.relative_to(ROOT))] = sha(receipt)
        pins.update(closure["inputs_sha256"])
    for path in [*reads,*paths,HERE/"check.py",HERE/"native.rs"]:
        if path.is_file():
            key=str(path.relative_to(ROOT))
            if key in pins and pins[key]!=sha(path):
                raise ValueError(f"predecessor input changed: {key}")
            pins[key]=sha(path)
    total = driver.strict([*flags,"--no-cheating","--compile",lib],work)
    toolkit=Path(os.environ["ZDR_VERUS_TOOLS"]).resolve()
    rustc=subprocess.check_output(["rustup","which","rustc"],text=True).strip()
    search=[arg for path in (toolkit,roster,boundary,work) for arg in ("-L",f"dependency={path}")]
    binary=work/"native-selector"
    subprocess.run([rustc,"--edition=2021",*search,"--extern",f"exhaustion_proof={work}/liblib.rlib",
                    "--extern",f"vstd={toolkit}/libvstd.rlib",HERE/"native.rs","-o",binary],check=True)
    cases=subprocess.check_output([binary],text=True,timeout=30).splitlines()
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
    if focus:
        return {"focused_imports":True,"joined":total,"semantic_controls":rejected,"native_cases":cases}
    changed=[key for key,value in pins.items() if sha(ROOT/key)!=value]
    if changed:
        raise ValueError(f"source changed during verification: {changed}")
    return {"verified":{"boundary":count,**closure["verified"],"causal_exhaustion":total},
            "toolchain":identity,"inputs_sha256":pins,"staged_endpoint_sha256":{str(p.relative_to(lib.parent)):sha(p) for p in lib.parent.rglob("*.rs")},
            "fresh_exports_sha256":{**closure["exports_sha256"],**{n:sha(boundary/n) for n in ("confined_boundary.vir","libconfined_boundary.rlib")}},
            "strict_flags":["--no-cheating","--compile"],"semantic_controls":rejected,"native_cases":cases}


if __name__=="__main__":
    args=argparse.ArgumentParser()
    args.add_argument("--focus",nargs=2,metavar=("BOUNDARY","ROSTER"))
    with tempfile.TemporaryDirectory(prefix="causal-exhaustion-") as tmp:
        print(json.dumps(check(Path(tmp),args.parse_args().focus),indent=2,sort_keys=True))
