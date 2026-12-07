"""Compile the actual dynamic driver with the original challenged-worker resource meter."""
import argparse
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
POP = PROOF / "padded-dynamic-dispatch-population"

def check(work, focus):
    parent = runpy.run_path(str(POP / "check.py"))
    rank, driver, native, verus, boundary, roster, identity, count, closure = parent["imports"](work, focus)
    with native.checkout_reads() as reads:
        lib, paths = runpy.run_path(str(POP / "stage.py"))["stage"](work, vars(native))
    modules = {"interleaved_work":PROOF/"padded-interleaved-roster/work.rs", "scans":HERE/"scans.rs", "dynamic_meter":HERE/"dynamic.rs"}
    with lib.open("a") as out:
        for mod, path in modules.items():
            target=lib.with_name(mod+".rs")
            if target.exists():
                raise ValueError("duplicate staged module: "+mod)
            if mod=="scans":
                text=path.read_text()
                anchor="use crate::{machine::*,tester,work};"
                if text.count(anchor)!=1: raise ValueError("meter imports changed")
                target.write_text(text.replace(anchor,"use crate::{machine::*,tester,interleaved_work as work};"))
            else:
                shutil.copyfile(path,target)
            out.write(f"pub mod {mod};\n")
    flags=[verus,"--edition=2021","--crate-type","lib","--num-threads","4","--rlimit","45","--triggers-mode","silent",*native.import_flags(roster,boundary)]
    if focus:
        code,out=driver.run([*flags,"--verify-only-module","dynamic_meter",lib],work)
        if code: raise ValueError(out[-10000:])
        return out.strip()
    pins={}
    sha=rank["sha"]
    for receipt in (POP/"evidence.json", HERE/"evidence.json"):
        for key,val in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if pins.setdefault(key,val)!=val: raise ValueError("conflicting parent: "+key)
        pins[str(receipt.relative_to(ROOT))]=sha(receipt)
    for key,val in closure["inputs_sha256"].items():
        if pins.setdefault(key,val)!=val: raise ValueError("conflicting import: "+key)
    for path in [*reads,*paths,*modules.values(),Path(__file__).resolve(),POP/"stage.py",POP/"check.py"]:
        if path.is_file():
            key=str(path.relative_to(ROOT))
            if pins.setdefault(key,sha(path))!=sha(path): raise ValueError("changed source: "+key)
    total=driver.strict([*flags,"--no-cheating","--compile",lib],work)
    controls=[]
    for name,module,fn,before,after in CONTROLS:
        path=lib.with_name(module+".rs")
        original=path.read_text()
        if original.count(before)!=1: raise ValueError(name)
        path.write_text(original.replace(before,after))
        try:
            code,out=driver.run([*flags,"--verify-only-module","dynamic_meter","--verify-function",fn,lib],work)
        finally:
            path.write_text(original)
        error=re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)",out,re.M)
        if code!=1 or not error or re.search(r"^error\[E|resource limit|timed out|internal error",out,re.M|re.I): raise ValueError(name+"\n"+out[-4500:])
        controls.append({"mutation":name,"function":fn,"error":error[1]})
    if any(sha(ROOT/k)!=v for k,v in pins.items()): raise ValueError("changed checkout during verification")
    return {"verified":{"boundary":count,**closure["verified"],"dynamic_tester_budget":total},
            "strict_flags":["--no-cheating","--compile"],"semantic_controls":controls,
            "inputs_sha256":pins,"staged_sha256":{str(p.relative_to(lib.parent)):sha(p) for p in lib.parent.rglob("*.rs")},
            "toolchain":identity}
CONTROLS=[
    ("admit_unchecked_intercepted_operands","dynamic_meter","intercepted","requires scans::admitted(z),","requires true,"),
    ("erase_local_seal_work","dynamic_meter","metered","a.0+a.1<=4*outside.other.len()*bound","a.0+a.1<=0nat"),
    ("accept_arbitrary_second_DH_width","dynamic_meter","worker","((pop.group.encode)((pop.group.dh)(k,n.0))).len()==32","((pop.group.encode)((pop.group.dh)(k,n.0))).len()>=0"),
    ("drop_numeric_cap_at_ticket","dynamic_meter","ticket","==crate::normalized::priced::<N,_>","==(true || true) || false && crate::normalized::priced::<N,_>"),
]
if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--focus",nargs=2)
    with tempfile.TemporaryDirectory(prefix="dynamic-meter-") as tmp:
        print(json.dumps(check(Path(tmp),parser.parse_args().focus),indent=2,sort_keys=True))
