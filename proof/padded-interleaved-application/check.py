"""Verify the reached-send application, physical read backend and bounded retry comparison."""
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
REG = PROOF / "padded-causal-exhaustion"
SPLIT = PROOF / "padded-continuation-port"
EAGER = PROOF / "padded-eager-simulator"
NATIVE = PROOF / "padded-cutoff-schedule/native.py"


def stage(work,native):
    import shutil
    lib,paths=runpy.run_path(str(REG/"stage.py"))["stage"](work,native)
    roster=PROOF/"padded-interleaved-roster"
    game=PROOF/"padded-delayed-request/delayed.rs"
    files={"delayed":game,"machine":roster/"machine.rs","tester":roster/"tester.rs",
           "hybrid":roster/"hybrid.rs","normalized":roster/"normalized.rs",
           "frame_backend":HERE/"frame_backend.rs","dynamic_retry":HERE/"retry.rs","interleaved":HERE/"interleaved.rs"}
    native_return=PROOF/"padded-private-return/private_return.rs"
    native_source=PROOF/"padded-delayed-honest-request/delayed.rs"
    queued=native_return.read_text().split("pub open spec fn queued(",1)[1].split("pub struct Held",1)[0]
    delivered=native_source.read_text().split("pub proof fn confirmed_delivery",1)[1].split("// Build a packet-game",1)[0]
    joined=lib.with_name("native_return.rs")
    joined.write_text("use vstd::prelude::*; use crate::{addressed::{self,Address},queue_game as e,joint as g}; verus! {\n"
                      +"pub open spec fn queued("+queued+"pub proof fn confirmed_delivery"+delivered+"}\n")
    with lib.open("a") as out:
        out.write("pub mod native_return;\n")
        for name,path in files.items():
            shutil.copyfile(path,lib.with_name(name+".rs"))
            out.write(f"pub mod {name};\n")
    return lib,[*paths,REG/"stage.py",native_return,native_source,*files.values(),HERE/"check.py"]

def check(work, focus, function):
    native = runpy.run_path(str(NATIVE))
    split = runpy.run_path(str(SPLIT/"check.py"))
    driver = runpy.run_path(str(split["BOUNDARY"]))
    rank = runpy.run_path(str(split["RANK"]))
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    sha = rank["sha"]
    if focus:
        boundary, roster = [p.resolve() for p in focus]
    else:
        identity = rank["tools_identity"](verus)
        boundary, count = driver["boundary"](work,verus)
        roster, closure = native["exports"](work,boundary,verus)
    with native["checkout_reads"]() as reads:
        lib, paths = stage(work,native)
    flags = rank["flags"](verus,boundary,roster)
    if focus:
        options = ["--verify-only-module",os.getenv("ZDR_FOCUS_MODULE","interleaved")]
        if function:
            options += ["--verify-function",function]
        code, output = driver["run"]([*flags,*options,lib],work)
        if code:
            raise ValueError(output[-16000:])
        return output.strip()
    pins = {**closure["inputs_sha256"], **{str(p.relative_to(ROOT)):sha(p) for p in [*paths,*reads] if p.is_file()}}
    for receipt in [REG/"evidence.json",PROOF/"padded-delayed-request/evidence.json",PROOF/"padded-interleaved-roster/evidence.json",PROOF/"padded-delayed-honest-request/evidence.json"]:
        pins.update(json.loads(receipt.read_bytes())["inputs_sha256"])
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
    joined = driver["strict"]([*flags,"--no-cheating","--compile",lib],work)
    failures = []
    for name, module, fn, old, new in CONTROLS:
        path=lib.with_name(module+".rs")
        original=path.read_text()
        if original.count(old)!=1:
            raise ValueError(name)
        path.write_text(original.replace(old,new))
        try:
            code, out = driver["run"]([*flags,"--verify-only-module",module,"--verify-function",fn,lib],work)
        finally:
            path.write_text(original)
        err=re.search(r"^error: (postcondition not satisfied|precondition not satisfied|assertion failed)",out,re.M)
        if code!=1 or not err or re.search(r"^error\[E|resource limit|timed out|internal error",out,re.M|re.I):
            raise ValueError(name+"\n"+out[-6000:])
        failures.append({"mutation":name,"target":fn,"error":err[1]})
    if any(sha(ROOT/key)!=pin for key,pin in pins.items()):
        raise ValueError("changed input")
    return {"verified":{"boundary":count,**closure["verified"],"interleaved_application":joined},"rejected":failures,"inputs_sha256":pins,**identity}

CONTROLS=[
    ("close_at_exact_positive_budget","frame_backend","copy_frame","let end=remaining<k.budget;","let end=remaining<=k.budget;"),
    ("publish_an_empty_response","interleaved","publication",
     "Some((r.view.traffic.unwrap().0,frame))","Some((r.view.traffic.unwrap().0,None))"),
    ("deliver_a_foreign_request","interleaved","protected_admission",
     " || presented!=seat.view.traffic.unwrap().0",""),
    ("overwrite_an_awaiting_receipt","interleaved","protected_admission",
     " || u.app.queue.0.0.awaiting_receipt.contains_key(key)",""),
    ("save_a_different_private_prompt","interleaved","request_at_cut",
     "Some(packet_game::request(roster::stock::zero_id(),input))","Some(packet_game::request(roster::stock::zero_id(),seq![]))"),
    ("hide_a_premature_terminal_read","interleaved","physical_return",
     "inconsistent:u.inconsistent || bad","inconsistent:u.inconsistent"),
    ("ignore_unequal_stops","dynamic_retry","earliest","if x.len()==y.len(){None}","if true{None}"),
    ("omit_failed_tape_charge","dynamic_retry","numeric","<=c*m*cap+d*(c*(lc+rc)+f),","<=c*m*cap+d*(c*(lc+rc)),"),
]

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--focus",nargs=2,type=Path)
    parser.add_argument("--function")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp),args.focus,args.function),indent=2,sort_keys=True))
