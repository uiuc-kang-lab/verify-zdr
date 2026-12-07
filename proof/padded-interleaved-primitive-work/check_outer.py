"""Check the supported-ticket corollary against the exact verified dynamic-meter graph."""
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
CONTROLS = [
    ("use_an_unselected_coin_sequence", "caps", "c::active(params,choice,cs)", "c::active(params,choice,seq![])"),
    ("omit_active_setup_caps", "outer", "setup::<N,_,_,_,_,_,_,_>(v,p) && des::supported(p.coins,seq![],caps::<N,D,_,_,_,_,_,_,_>(v,p,choice,d))", "setup::<N,_,_,_,_,_,_,_>(v,p)"),
    ("erase_the_weighted_fee", "outer", "<=outer::mix(rows,common,get,|b:outer::Counts|b.fee)", "<=0nat"),
]


def check(work, focus):
    parent = runpy.run_path(str(POP / "check.py"))
    rank, driver, native, verus, boundary, roster, identity, count, closure = parent["imports"](work, focus)
    with native.checkout_reads() as reads:
        lib, paths = runpy.run_path(str(POP / "stage.py"))["stage"](work, vars(native))
    meter = json.loads((HERE / "dynamic-evidence.json").read_bytes())
    sha = rank["sha"]
    modules = {"interleaved_work": PROOF/"padded-interleaved-roster/work.rs", "scans": HERE/"scans.rs", "dynamic_meter": HERE/"dynamic.rs"}
    with lib.open("a") as out:
        for name, path in modules.items():
            data = path.read_text()
            if name == "scans":
                data = data.replace("use crate::{machine::*,tester,work};", "use crate::{machine::*,tester,interleaved_work as work};")
            lib.with_name(name+".rs").write_text(data)
            out.write(f"pub mod {name};\n")
    prior_stage = {str(p.relative_to(lib.parent)): sha(p) for p in lib.parent.rglob("*.rs")}
    if prior_stage != meter["staged_sha256"]:
        raise ValueError("staged predecessor differs from checked dynamic meter")
    target = lib.with_name("outer_meter.rs")
    shutil.copyfile(HERE/"outer.rs", target)
    with lib.open("a") as out:
        out.write("pub mod outer_meter;\n")
    flags = [verus,"--edition=2021","--crate-type","lib","--num-threads","4","--rlimit","45","--triggers-mode","silent",*native.import_flags(roster,boundary)]
    if focus:
        code, log = driver.run([*flags,"--verify-only-module","outer_meter",lib], work)
        if code: raise ValueError(log[-12000:])
        return log.strip()
    pins = dict(meter["inputs_sha256"])
    for name, value in closure["inputs_sha256"].items():
        if pins.setdefault(name,value) != value: raise ValueError("changed import: "+name)
    for path in [*reads,*paths,*modules.values(),HERE/"dynamic-evidence.json",HERE/"outer.rs",Path(__file__).resolve()]:
        if path.is_file():
            name = str(path.relative_to(ROOT))
            if pins.setdefault(name,sha(path)) != sha(path): raise ValueError("changed source: "+name)
    total = driver.strict([*flags,"--no-cheating","--compile",lib], work)
    controls = []
    original = target.read_text()
    for label, tag, before, after in CONTROLS:
        if original.count(before) != 1: raise ValueError(label)
        target.write_text(original.replace(before,after))
        fn = "active_setup" if tag == "caps" else "application"
        try:
            code, log = driver.run([*flags,"--verify-only-module","outer_meter","--verify-function",fn,lib],work)
        finally:
            target.write_text(original)
        error = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)",log,re.M)
        if code != 1 or not error or re.search(r"^error\[E|resource limit|timed out|internal error",log,re.M|re.I):
            raise ValueError(label+"\n"+log[-6000:])
        controls.append({"mutation":label,"target":fn,"error":error[1]})
    if any(sha(ROOT/k)!=v for k,v in pins.items()): raise ValueError("changed checkout during verification")
    return {"verified":{"boundary":count,**closure["verified"],"dynamic_outer_application":total},
            "strict_flags":["--no-cheating","--compile"],"semantic_controls":controls,"inputs_sha256":pins,
            "staged_sha256":{str(p.relative_to(lib.parent)):sha(p) for p in lib.parent.rglob("*.rs")},"toolchain":identity}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--focus",nargs=2)
    with tempfile.TemporaryDirectory(prefix="outer-meter-") as tmp:
        print(json.dumps(check(Path(tmp),parser.parse_args().focus),indent=2,sort_keys=True))
