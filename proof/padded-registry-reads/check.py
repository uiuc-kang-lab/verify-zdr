"""Rebuild the measured epoch registry and eager schedule in one nominal type graph."""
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
REG = PROOF / "padded-continuation-registry"
SPLIT = PROOF / "padded-continuation-port"
EAGER = PROOF / "padded-eager-simulator"
NATIVE = PROOF / "padded-cutoff-schedule/native.py"


def stage(work, native):
    eager = runpy.run_path(str(EAGER / "check.py"))
    split = runpy.run_path(str(SPLIT / "check.py"))
    lib, paths = eager["stage"](work, native)
    ep = work / "endpoint"
    ep.mkdir()
    endpoint, more = split["stage"](ep)
    for path in endpoint.parent.iterdir():
        if path.name in ("lib.rs", "forward.rs"):
            continue
        dest = lib.parent / path.name
        if dest.exists():
            raise ValueError(path.name)
        if path.is_dir():
            shutil.copytree(path, dest)
        else:
            shutil.copyfile(path, dest)
    shutil.copytree(ep / "padded-record", work / "padded-record")
    with lib.open("a") as out:
        out.write(endpoint.read_text().replace("pub mod forward;", ""))
        out.write("\npub mod reads; pub mod offer_buffer; pub mod issued_outputs;\n")
    split_path = lib.parent / split["SPLIT"]
    with split_path.open("a") as out:
        out.write("\npub mod registry;\n")
    split_path.with_suffix("").mkdir()
    shutil.copyfile(REG / "registry.rs", split_path.with_suffix("") / "registry.rs")
    section = eager["section"]
    view = PROOF / "shared-responder-v2/issued_outputs.rs"
    enum = section(view.read_text(), "pub enum AnswerView", "pub open spec fn view")
    (lib.parent / "issued_outputs.rs").write_text("use vstd::prelude::*; verus! {"+enum+"}")
    offer = PROOF / "padded-simulator-offer/offer.rs"
    (lib.parent / "offer_buffer.rs").write_text(offer.read_text().replace("use issued_outputs::","use crate::issued_outputs::"))
    port = PROOF / "padded-simulator-port/port.rs"
    src = port.read_text()
    with (lib.parent / "wire_port.rs").open("a") as out:
        out.write("use crate::{ideal,network_ideal as net,offer_buffer as o,forward::PublicPort,reader,issued_outputs::AnswerView};\nverus! {\n")
        out.write(section(src,"pub open spec fn offer(","pub open spec fn part("))
        out.write(section(src,"pub open spec fn query(","pub open spec fn slice("))
        out.write("}\n")
    shutil.copyfile(HERE / "reads.rs", lib.with_name("reads.rs"))
    return lib, [*paths,*more,view,offer,port,REG/"registry.rs",SPLIT/"check.py",EAGER/"check.py",HERE/"reads.rs",HERE/"check.py"]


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
        options = ["--verify-only-module","reads"]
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
    failures = []
    path = lib.with_name("reads.rs")
    original = path.read_text()
    for name, fn, old, new in CONTROLS:
        if original.count(old)!=1:
            raise ValueError(name)
        path.write_text(original.replace(old,new))
        try:
            code, out = driver["run"]([*flags,"--verify-only-module","reads","--verify-function",fn,lib],work)
        finally:
            path.write_text(original)
        err=re.search(r"^error: (postcondition not satisfied|precondition not satisfied|assertion failed)",out,re.M)
        if code!=1 or not err or re.search(r"^error\[E|resource limit|timed out|internal error",out,re.M|re.I):
            raise ValueError(name+"\n"+out[-6000:])
        failures.append({"mutation":name,"target":fn,"error":err[1]})
    if any(sha(ROOT/key)!=pin for key,pin in pins.items()):
        raise ValueError("changed input")
    return {"verified":{"boundary":count,**closure["verified"],"joined_eager_registry":joined},"rejected":failures,"inputs_sha256":pins,**identity}

CONTROLS = [
    ("accept_stale_cursor","Replay::dispatch","k.offset==j.offset && ",""),
    ("restart_registry_fragment_at_zero","observe","book.fragment(k)","book.fragment(w::Read{offset:0,..k})"),
    ("let_pending_cover_visible_bytes","read","_=>false,\n            }","Origin::Pending(key)=>key==k,_=>false,\n            }"),
    ("erase_reached_read_evidence","no_miss","(act matches s::Action::Read(q) ==> covered(l,x,q)) && ",""),
]

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--focus",nargs=2,type=Path)
    parser.add_argument("--function")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp),args.focus,args.function),indent=2,sort_keys=True))
