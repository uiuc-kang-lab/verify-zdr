"""Verify complete adaptive wait histories on the existing controller and confirmed application."""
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
REG = PROOF / "padded-outstanding-read"
SPLIT = PROOF / "padded-continuation-port"
EAGER = PROOF / "padded-eager-simulator"
NATIVE = PROOF / "padded-cutoff-schedule/native.py"


def stage(work,native):
    lib, paths = runpy.run_path(str(REG/"check.py"))["stage"](work,native)
    eager=runpy.run_path(str(EAGER/"check.py"))
    section=eager["section"]
    once=eager["replace_once"]
    confirmed=PROOF/"padded-eager-confirmation"
    src=(confirmed/"confirmation.rs").read_text()
    network=PROOF/"padded-joint-schedule/network_ideal.rs"
    orig=section(network.read_text(),"pub open spec fn propose","pub open spec fn related")
    orig=once(orig,"i::plan::<D>(idx,m.0,cmd)","plan::<D>(idx,m.0,cmd)")
    src=once(src,"// ORIGINAL_IDEAL_WORLD",orig)
    old=(EAGER/"eager.rs").read_text()
    rest=old[old.index("pub open spec fn missed"):old.rindex("\n}")]
    lib.with_name("confirmation.rs").write_text(once(src,"// ORIGINAL_HISTORY_COMPARISON",rest.replace("order::world::<D>()","source_world::<D>()")))
    bound=PROOF/"padded-joint-schedule/bound.rs"
    helper=section(bound.read_text(),"proof fn triangle","proof fn side")
    lib.with_name("timed.rs").write_text(once((HERE/"timed.rs").read_text(),"// ORIGINAL_TRIANGLE",helper))
    with lib.open("a") as out:
        out.write("pub mod confirmation; pub mod timed;\n")
    return lib,[*paths,REG/"check.py",confirmed/"confirmation.rs",confirmed/"stage.py",EAGER/"eager.rs",network,bound,HERE/"timed.rs",HERE/"check.py"]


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
        options = ["--verify-only-module","timed"]
        if function:
            options += ["--verify-function",function]
        code, output = driver["run"]([*flags,*options,lib],work)
        if code:
            raise ValueError(output[-16000:])
        return output.strip()
    pins = {**closure["inputs_sha256"], **{str(p.relative_to(ROOT)):sha(p) for p in [*paths,*reads] if p.is_file()}}
    for receipt in [REG/"evidence.json",PROOF/"padded-eager-confirmation/evidence.json"]:
        pins.update(json.loads(receipt.read_bytes())["inputs_sha256"])
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
    joined = driver["strict"]([*flags,"--no-cheating","--compile",lib],work)
    failures = []
    path = lib.with_name("timed.rs")
    original = path.read_text()
    for name, fn, old, new in CONTROLS:
        if original.count(old)!=1:
            raise ValueError(name)
        path.write_text(original.replace(old,new))
        try:
            code, out = driver["run"]([*flags,"--verify-only-module","timed","--verify-function",fn,lib],work)
        finally:
            path.write_text(original)
        err=re.search(r"^error: (postcondition not satisfied|precondition not satisfied|assertion failed)",out,re.M)
        if code!=1 or not err or re.search(r"^error\[E|resource limit|timed out|internal error",out,re.M|re.I):
            raise ValueError(name+"\n"+out[-6000:])
        failures.append({"mutation":name,"target":fn,"error":err[1]})
    if any(sha(ROOT/key)!=pin for key,pin in pins.items()):
        raise ValueError("changed input")
    return {"verified":{"boundary":count,**closure["verified"],"timed_application":joined},"rejected":failures,"inputs_sha256":pins,**identity}

CONTROLS=[
    ("conceal_wait","poll","pending::Event::Wait(j) if j==k=>note(p,s,t,Visible::Wait(k),seq![])",
     "pending::Event::Wait(j) if j==k=>note(p,s,t,Visible::Denied,seq![])"),
    ("replace_physical_terminal_payload","single","if physical {s::Public::Read(pending::query(k),v.answer())} else {public}","public"),
    ("forward_honest_private_replies_to_corrupt_state","private_interface",
     "let allowed=private.filter(|reply:g::PrivateReply|p.corrupt.contains(reply.address));","let allowed=private;"),
    ("continue_after_visible_halt","stopped","if h.len()>0 && h.last().public is Halt","if false"),
    ("discard_first_private_disagreement","exact","else if a.private!=b.private","else if false"),
    ("misclassify_terminal_payload_change","categories","if k==j=>Class::Returned","if k==j=>Class::Timing"),
]

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--focus",nargs=2,type=Path)
    parser.add_argument("--function")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp),args.focus,args.function),indent=2,sort_keys=True))
