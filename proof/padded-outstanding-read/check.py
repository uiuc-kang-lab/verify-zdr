"""Rebuild the measured epoch registry and eager schedule in one nominal type graph."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
REG = PROOF / "padded-registry-reads"
SPLIT = PROOF / "padded-continuation-port"
EAGER = PROOF / "padded-eager-simulator"
NATIVE = PROOF / "padded-cutoff-schedule/native.py"


def stage(work,native):
    lib, paths = runpy.run_path(str(REG/"check.py"))["stage"](work,native)
    shutil.copyfile(HERE/"pending.rs",lib.with_name("pending.rs"))
    with lib.open("a") as out:
        out.write("pub mod pending;\n")
    return lib, [*paths,REG/"check.py",HERE/"pending.rs",HERE/"native.rs",HERE/"check.py"]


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
        options = ["--verify-only-module","pending"]
        if function:
            options += ["--verify-function",function]
        code, output = driver["run"]([*flags,*options,lib],work)
        if code:
            raise ValueError(output[-16000:])
        return output.strip()
    pins = {**closure["inputs_sha256"], **{str(p.relative_to(ROOT)):sha(p) for p in [*paths,*reads] if p.is_file()}}
    for receipt in [REG/"evidence.json",EAGER/"evidence.json"]:
        pins.update(json.loads(receipt.read_bytes())["inputs_sha256"])
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
    joined = driver["strict"]([*flags,"--no-cheating","--compile",lib],work)
    live = native_run(work,boundary,roster)
    failures = []
    path = lib.with_name("pending.rs")
    original = path.read_text()
    for name, fn, old, new in CONTROLS:
        if original.count(old)!=1:
            raise ValueError(name)
        path.write_text(original.replace(old,new))
        try:
            code, out = driver["run"]([*flags,"--verify-only-module","pending","--verify-function",fn,lib],work)
        finally:
            path.write_text(original)
        err=re.search(r"^error: (postcondition not satisfied|precondition not satisfied|assertion failed)",out,re.M)
        if code!=1 or not err or re.search(r"^error\[E|resource limit|timed out|internal error",out,re.M|re.I):
            raise ValueError(name+"\n"+out[-6000:])
        failures.append({"mutation":name,"target":fn,"error":err[1]})
    if any(sha(ROOT/key)!=pin for key,pin in pins.items()):
        raise ValueError("changed input")
    return {"verified":{"boundary":count,**closure["verified"],"outstanding_read":joined},"tcp":live,"rejected":failures,"inputs_sha256":pins,**identity}

def native_run(work,boundary,roster):
    toolkit = Path(os.environ.get("ZDR_VERUS_TOOLS",Path(os.environ["ZDR_VERUS"]).resolve().parent))
    rustc = subprocess.check_output(["rustup","which","rustc"],text=True).strip()
    search = [arg for d in (toolkit,roster,boundary,work) for arg in ("-L",f"dependency={d}")]
    binary=work/"tcp"
    subprocess.run([rustc,"--edition=2021",*search,"--extern",f"outstanding={work}/liblib.rlib",
                    "--extern",f"vstd={toolkit}/libvstd.rlib",HERE/"native.rs","-o",binary],check=True)
    return subprocess.check_output([binary],text=True,timeout=35).splitlines()

CONTROLS = [
    ("discard_ticket_on_wait","Table::poll","Status::Waiting=>Event::Wait(k),",
     "Status::Waiting=>{seat.call=None;Event::Wait(k)},"),
    ("accept_crossed_poll_budget","Table::poll"," || key.budget!=k.budget",""),
    ("turn_unreturned_read_into_absence","Table::poll","Status::Waiting=>Event::Wait(k),",
     "Status::Waiting=>Event::Complete(k,Returned::Absent),"),
    ("advance_memory_on_wait","wait_and_absence","match event {Event::Complete(k,v)=>ideal::ingest",
     "match event {Event::Wait(k)=>ideal::ingest(m,s::Public::Read(query(k),r::Answer::Absent)),Event::Complete(k,v)=>ideal::ingest"),
]

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--focus",nargs=2,type=Path)
    parser.add_argument("--function")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp),args.focus,args.function),indent=2,sort_keys=True))
