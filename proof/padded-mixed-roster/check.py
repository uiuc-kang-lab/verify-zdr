"""Verify the mixed causal tester, honest-only hybrid prices and corrupt callback costs."""
import json
import os
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PARENT = PROOF / "padded-roster-advantage"
CONTROLS = [
    ("inject_arm_into_corrupt_history", "mixed.rs", "mixed", "same", "let f=(a.choose)(s.public);",
     "let s=if arm{State{public:s.public.push(Public::Corrupt(a.id,seq![])),..s}}else{s};let f=(a.choose)(s.public);"),
    ("remove_adaptive_prior_view", "mixed.rs", "mixed", "same", "(a.choose)(before(c,p,a,h).public)", "(a.choose)(seq![])"),
    ("overwrite_another_corrupt_endpoint", "mixed.rs", "work", "turn_cost", "s.private.insert(id,action.next)", "s.private.insert(id+1,action.next)"),
    ("erase_authorization_work", "mixed.rs", "work", "turn_cost", "work:base+auth.1+action.work", "work:base+action.work"),
    ("omit_suffix_replay_budget", "work.rs", "work", "induced_work",
     "slots(p.take(i as int))+p[i as int].before+steps(p,i+1)", "steps(p,i+1)"),
    ("omit_honest_registration_and_fee", "mixed.rs", "price", "registered",
     "honest(c,prev).push(worker(c,prev,p.last()))", "honest(c,prev)"),
]


def verify(work):
    previous = runpy.run_path(str(PROOF/"padded-continuation-port/check.py"))
    driver = runpy.run_path(str(previous["BOUNDARY"]))
    native = runpy.run_path(str(previous["NATIVE"]))
    rank = runpy.run_path(str(previous["RANK"]))
    sha = rank["sha"]
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    parent = PARENT/"evidence.json"
    pins = json.loads(parent.read_bytes())["inputs_sha256"]
    changed = [path for path,h in pins.items() if sha(ROOT/path)!=h]
    if changed:
        raise ValueError(f"changed honest-price sources: {changed}")
    for path in (parent,HERE/"check.py",HERE/"stage.py",HERE/"mixed.rs",HERE/"work.rs",HERE/"price.rs"):
        pins[str(path.relative_to(ROOT))] = sha(path)
    boundary, n = driver["boundary"](work,verus)
    roster, closure = native["exports"](work,boundary,verus)
    pins.update(closure["inputs_sha256"])
    with native["checkout_reads"]() as reads:
        lib, paths = runpy.run_path(str(HERE/"stage.py"))["stage"](work)
    for path in [*paths, *(p for p in reads if p.is_file())]:
        name = str(path.relative_to(ROOT))
        actual = sha(path)
        if name in pins and pins[name]!=actual:
            raise ValueError(name)
        pins[name]=actual
    flags = [verus,"--crate-type","lib","--num-threads","4","--rlimit","50","--triggers-mode","silent",
             *native["import_flags"](roster,boundary)]
    count = driver["strict"]([*flags,"--no-cheating","--compile",lib],work)
    rejected = []
    for label,file,module,fn,old,new in CONTROLS:
        target = lib.parent/file
        original = target.read_text()
        if original.count(old)!=1:
            raise ValueError(f"changed mutation anchor: {label}")
        target.write_text(original.replace(old,new))
        try:
            code,output = driver["run"]([*flags,"--verify-only-module",module,"--verify-function",fn,lib],work)
        finally:
            target.write_text(original)
        error = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied|requires not satisfied)",output,re.M)
        if code!=1 or not error or re.search(r"^error\[E|resource limit|timed out|internal error",output,re.M|re.I):
            raise ValueError(f"{label}: {output[-4000:]}")
        rejected.append({"mutation":label,"target":f"{module}::{fn}","error":error[1]})
    changed = [name for name,h in pins.items() if sha(ROOT/name)!=h]
    if changed:
        raise ValueError(f"source changed during verification: {changed}")
    return {"verified":{"boundary":n,**closure["verified"],"mixed_roster":count},
            "strict_flags":["--no-cheating","--compile"], "toolchain":identity,"inputs_sha256":pins,
            "staged_endpoint_sha256":{str(p.relative_to(lib.parent)):sha(p) for p in lib.parent.rglob("*.rs")},
            "semantic_controls":rejected,"fresh_exports_sha256":{**closure["exports_sha256"],**{
                name:sha(boundary/name) for name in ("confined_boundary.vir","libconfined_boundary.rlib")}}}


if __name__=="__main__":
    with tempfile.TemporaryDirectory(prefix="mixed-roster-") as tmp:
        print(json.dumps(verify(Path(tmp)),indent=2,sort_keys=True))
