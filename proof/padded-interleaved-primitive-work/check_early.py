"""Verify the numerical envelope against the frozen supported-ticket application."""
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
    ("ignore_a_different_host", "all_epochs", "&& host_agrees(p,z,s,t)", ""),
    ("pass_a_nonterminal_open", "all_epochs", "if n==1{true}else{false}", "true"),
    ("suppress_unclassified_live_fee", "weighted", "if saved{0nat}else{support::mass(ws)}", "0nat"),
]


def check(work, focus):
    parent = runpy.run_path(str(POP / "check.py"))
    rank, driver, native, verus, boundary, roster, identity, count, closure = parent["imports"](work, focus)
    with native.checkout_reads() as reads:
        lib, paths = runpy.run_path(str(POP / "stage.py"))["stage"](work, vars(native))
    meter = json.loads((HERE / "envelope-evidence.json").read_bytes())
    sha = rank["sha"]
    modules = {"interleaved_work": PROOF/"padded-interleaved-roster/work.rs", "scans": HERE/"scans.rs", "dynamic_meter": HERE/"dynamic.rs", "outer_meter": HERE/"outer.rs", "envelope": HERE/"envelope.rs"}
    with lib.open("a") as out:
        for name, path in modules.items():
            data = path.read_text()
            if name == "scans":
                data = data.replace("use crate::{machine::*,tester,work};", "use crate::{machine::*,tester,interleaved_work as work};")
            lib.with_name(name+".rs").write_text(data)
            out.write(f"pub mod {name};\n")
    prior_stage = {str(p.relative_to(lib.parent)): sha(p) for p in lib.parent.rglob("*.rs")}
    if prior_stage != meter["staged_sha256"]:
        raise ValueError("staged predecessor differs from checked outer application")
    target = lib.with_name("early.rs")
    shutil.copyfile(HERE/"early.rs", target)
    with lib.open("a") as out:
        out.write("pub mod early;\n")
    flags = [verus,"--edition=2021","--crate-type","lib","--num-threads","4","--rlimit","45","--triggers-mode","silent",*native.import_flags(roster,boundary)]
    if focus:
        code, log = driver.run([*flags,"--verify-only-module","early",lib], work)
        if code: raise ValueError(log[-12000:])
        return log.strip()
    pins = dict(meter["inputs_sha256"])
    for name, value in closure["inputs_sha256"].items():
        if pins.setdefault(name,value) != value: raise ValueError("changed import: "+name)
    for path in [*reads,*paths,*modules.values(),HERE/"envelope-evidence.json",HERE/"early.rs",Path(__file__).resolve()]:
        if path.is_file():
            name = str(path.relative_to(ROOT))
            if pins.setdefault(name,sha(path)) != sha(path): raise ValueError("changed source: "+name)
    total = driver.strict([*flags,"--no-cheating","--compile",lib], work)
    controls = []
    original = target.read_text()
    for label, tag, before, after in CONTROLS:
        if original.count(before) != 1: raise ValueError(label)
        target.write_text(original.replace(before,after))
        fn = tag
        try:
            code, log = driver.run([*flags,"--verify-only-module","early","--verify-function",fn,lib],work)
        finally:
            target.write_text(original)
        error = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied|requires not satisfied)",log,re.M)
        if code != 1 or not error or re.search(r"^error\[E|resource limit|timed out|internal error",log,re.M|re.I):
            raise ValueError(label+"\n"+log[-6000:])
        controls.append({"mutation":label,"target":fn,"error":error[1]})
    if any(sha(ROOT/k)!=v for k,v in pins.items()): raise ValueError("changed checkout during verification")
    return {"verified":{"boundary":count,**closure["verified"],"early_dispatch_saving":total},
            "strict_flags":["--no-cheating","--compile"],"semantic_controls":controls,"inputs_sha256":pins,
            "staged_sha256":{str(p.relative_to(lib.parent)):sha(p) for p in lib.parent.rglob("*.rs")},"toolchain":identity}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--focus",nargs=2)
    with tempfile.TemporaryDirectory(prefix="early-dispatch-") as tmp:
        print(json.dumps(check(Path(tmp),parser.parse_args().focus),indent=2,sort_keys=True))
