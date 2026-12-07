"""Join delayed private input, its established roles, and the confirmed protected queue."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
REG = PROOF / "padded-wait-experiment"
SPLIT = PROOF / "padded-continuation-port"
EAGER = PROOF / "padded-eager-simulator"
NATIVE = PROOF / "padded-cutoff-schedule/native.py"


def stage(work,native):
    lib, paths = runpy.run_path(str(REG/"check.py"))["stage"](work,native)
    src=lib.parent
    approve=PROOF/"padded-approved-session/approved.rs"
    with lib.with_name("client.rs").open("a") as out:
        out.write(approve.read_text()+"\n"+(HERE/"client.in").read_text())
    joined=PROOF/"padded-issued-session/issued.rs"
    handler=PROOF/"padded-handler/handler.rs"
    lib.with_name("issued.rs").write_text(joined.read_text()+"\n"+handler.read_text()+"\n"+(HERE/"issued.in").read_text())
    with lib.with_name("flights.rs").open("a") as out:
        out.write((HERE/"flights.in").read_text())
    ret=PROOF/"padded-private-return/private_return.rs"
    shutil.copyfile(ret,lib.with_name("private_return.rs"))
    with lib.open("a") as out:
        out.write("pub use queue_game as experiment; pub mod issued; pub mod private_return; pub mod result_registry; pub mod delayed;\n")
    req=PROOF/"padded-private-request/check.py"
    submission=PROOF/"padded-private-submission/check.py"
    runpy.run_path(str(req))["install"](lib)
    runpy.run_path(str(submission))["install"](lib)
    game=PROOF/"padded-delayed-request/delayed.rs"
    shutil.copyfile(game,lib.with_name("delayed_game.rs"))
    with lib.open("a") as out:
        out.write("pub mod delayed_game;\n")
    with lib.with_name("submission.rs").open("a") as out:
        out.write((HERE/"operand.in").read_text())
    registry=PROOF/"padded-return-registry/registry.rs"
    shutil.copyfile(registry,src/"result_registry.rs")
    shutil.copyfile(HERE/"delayed.rs",src/"delayed.rs")
    return lib,[*paths,REG/"check.py",approve,joined,handler,ret,req,submission,registry,
        game,HERE/"client.in",HERE/"operand.in",HERE/"issued.in",HERE/"flights.in",HERE/"delayed.rs",HERE/"check.py",HERE/"choice.in",PROOF/"padded-outstanding-read/native.rs"]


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
        options = ["--verify-only-module","delayed"]
        if function:
            options += ["--verify-function",function]
        code, output = driver["run"]([*flags,*options,lib],work)
        if code:
            raise ValueError(output[-16000:])
        return output.strip()
    pins = {**closure["inputs_sha256"], **{str(p.relative_to(ROOT)):sha(p) for p in [*paths,*reads] if p.is_file()}}
    for receipt in [REG/"evidence.json",PROOF/"padded-private-submission/evidence.json",PROOF/"padded-return-registry/evidence.json",PROOF/"padded-delayed-request/evidence.json"]:
        pins.update(json.loads(receipt.read_bytes())["inputs_sha256"])
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
    joined = driver["strict"]([*flags,"--no-cheating","--compile",lib],work)
    live=native_choice(work,boundary,roster)
    failures = []
    path = lib.with_name("delayed.rs")
    original = path.read_text()
    for name, fn, old, new in CONTROLS:
        if original.count(old)!=1:
            raise ValueError(name)
        path.write_text(original.replace(old,new))
        try:
            code, out = driver["run"]([*flags,"--verify-only-module","delayed","--verify-function",fn,lib],work)
        finally:
            path.write_text(original)
        err=re.search(r"^error: (postcondition not satisfied|precondition not satisfied|assertion failed)",out,re.M)
        if code!=1 or not err or re.search(r"^error\[E|resource limit|timed out|internal error",out,re.M|re.I):
            raise ValueError(name+"\n"+out[-6000:])
        failures.append({"mutation":name,"target":fn,"error":err[1]})
    if any(sha(ROOT/key)!=pin for key,pin in pins.items()):
        raise ValueError("changed input")
    return {"verified":{"boundary":count,**closure["verified"],"delayed_submission":joined},"tcp":live,"rejected":failures,"inputs_sha256":pins,**identity}

def native_choice(work,boundary,roster):
    fixture=(PROOF/"padded-outstanding-read/native.rs").read_text()
    prefix=runpy.run_path(str(EAGER/"check.py"))["section"](fixture,"use outstanding::pending", "fn done(")
    main=work/"choice.rs"
    main.write_text(prefix+(HERE/"choice.in").read_text())
    toolkit=Path(os.environ.get("ZDR_VERUS_TOOLS",Path(os.environ["ZDR_VERUS"]).resolve().parent))
    rustc=subprocess.check_output(["rustup","which","rustc"],text=True).strip()
    flags=[arg for d in (toolkit,boundary,roster,work) for arg in ("-L",f"dependency={d}")]
    subprocess.run([rustc,"--edition=2021",*flags,"--extern",f"outstanding={work}/liblib.rlib",
        "--extern",f"vstd={toolkit}/libvstd.rlib",main,"-o",work/"choice"],check=True)
    return subprocess.check_output([work/"choice"],text=True,timeout=25).splitlines()


CONTROLS=[
    ("replace_private_input_with_public_signal","submit_at","h.client,&body)","h.client,&signal)"),
    ("choose_early_prompt_after_interleaving","Adaptive::next","if cut.overlap {&self.prompts.during}","if cut.overlap {&self.prompts.before}"),
    ("mistag_other_return_as_own","physical_step","Seen::Return(j.socket),_=>Seen::Other};","Seen::Return(k.socket^1),_=>Seen::Other};"),
    ("skip_private_queue_installation","install_source","*source=Ghost(installed(source@,book.state()));true","true"),
]

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--focus",nargs=2,type=Path)
    parser.add_argument("--function")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp),args.focus,args.function),indent=2,sort_keys=True))
