"""Rebuild the native continuation graph and check its provider-owned epoch registry."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = HERE.parent / "padded-continuation-port"
MODULE = "flights::session::split::registry"

def check(work, focus, function):
    parent = runpy.run_path(str(BASE / "check.py"))
    driver = runpy.run_path(str(parent["BOUNDARY"]))
    rank = runpy.run_path(str(parent["RANK"]))
    native = runpy.run_path(str(parent["NATIVE"]))
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    sha = rank["sha"]
    if focus:
        boundary, roster = [p.resolve() for p in focus]
    else:
        identity = rank["tools_identity"](verus)
        boundary, boundary_count = driver["boundary"](work, verus)
        roster, closure = native["exports"](work, boundary, verus)
    with native["checkout_reads"]() as reads:
        lib, inputs = parent["stage"](work)
    split = lib.parent / parent["SPLIT"]
    with split.open("a") as output:
        output.write("\npub mod registry;\n")
    folder = split.with_suffix("")
    folder.mkdir()
    source = HERE / "registry.rs"
    article = folder / source.name
    shutil.copyfile(source, article)
    flags = rank["flags"](verus, boundary, roster)
    if focus:
        flags.extend(["--verify-only-module", MODULE])
        if function:
            flags.extend(["--verify-function", function])
        code, output = driver["run"]([*flags, lib], work)
        count = re.search(r"verification results:: (\d+) verified, 0 errors", output)
        if code or not count:
            raise ValueError(output[-12000:])
        return {"focused_verified": int(count[1])}
    receipt = BASE / "evidence.json"
    imported = json.loads(receipt.read_bytes())["inputs_sha256"]
    if any(sha(ROOT / key) != pin for key,pin in imported.items()):
        raise ValueError("charged source differs from parent proof receipt")
    pinned = {*inputs, *(p for p in reads if p.is_file()), source, HERE/"check.py", receipt}
    pins = {**closure["inputs_sha256"], **imported, **{str(p.relative_to(ROOT)):sha(p) for p in pinned}}
    count = driver["strict"]([*flags,"--no-cheating","--compile",lib],work)
    failures = []
    original = article.read_text()
    for label,target,before,after in [
        ("reuse_first_epoch_ordinal","Registry::issue","let id=self.rows.len();","let id=0usize;"),
        ("retarget_approved_ephemeral","Registry::approve","Q,R,id,cut)","Q,R,id^1,cut)"),
        ("write_request_on_service_socket","Registry::handoff","split::handoff(s,&mut self.sockets[id].0)","split::handoff(s,&mut self.sockets[id].1)"),
        ("handoff_other_retained_session","Registry::handoff","let seat=&mut self.rows[id];\n        let Some(Phase::Two(s))",
            "let seat=&mut self.rows[0];\n        let Some(Phase::Two(s))"),
    ]:
        if original.count(before) != 1:
            raise ValueError(label)
        article.write_text(original.replace(before,after))
        try:
            code, out = driver["run"]([*flags,"--verify-only-module",MODULE,"--verify-function",target,lib],work)
        finally:
            article.write_text(original)
        error = re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied)",out,re.M)
        if code != 1 or not error or re.search(r"resource limit|timed out|internal error|^error\[E",out,re.M|re.I):
            raise ValueError(label + "\n" + out[-7000:])
        failures.append({"mutation":label, "target":target, "error":error[1]})
    if any(sha(ROOT/key)!=pin for key,pin in pins.items()):
        raise ValueError("changed source during verification")
    return {"verified":{"boundary":boundary_count,**closure["verified"],"registry_crate":count},
            "strict_flags":["--no-cheating","--compile"], "inputs_sha256":pins,
            "toolchain":identity, "semantic_controls":failures,
            "staged_endpoint_sha256":{str(p.relative_to(lib.parent)):sha(p) for p in lib.parent.rglob("*.rs")}}

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--focus",type=Path,nargs=2)
    parser.add_argument("--function")
    args=parser.parse_args()
    if args.function and not args.focus:
        parser.error("--function requires --focus")
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp),args.focus,args.function),indent=2,sort_keys=True))
