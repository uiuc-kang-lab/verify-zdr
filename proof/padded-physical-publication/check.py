"""Verify native counts, readable prefixes and custody on stopped continuation writes."""
import json
import os
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PARENT = PROOF / "padded-continuation-port"
PHYSICAL = "flights::session::split::physical"
PATH = "flights/session/physical.rs"
CONTROLS = [
    ("discard_native_write_count", PATH, PHYSICAL, "Physical::write", "self.accepted=offset+n;", "self.accepted=offset;"),
    ("grant_on_failed_flush", PATH, PHYSICAL, "Physical::finish",
     "if !matches!(self.writer,Writer::Published) || !matches!(self.peer,Peer::Open)", "if false"),
    ("pending_read_returns_eof", PATH, PHYSICAL, "Physical::read",
     "if !returned {return ReadEvent::Pending;}", "if !returned {self.peer=Peer::Eof;return ReadEvent::Eof;}"),
    ("read_wrong_socket", PATH, PHYSICAL, "Physical::read", "if a!=k.socket || p!=k.phase", "if p!=k.phase"),
    ("forward_application_transfer", PATH, PHYSICAL, "Physical::write", "let length=bytes.len();",
     "let length=bytes.len();let _=crate::forward::activate(h,Prefix::First{socket,offset,budget:1});"),
    ("erase_prefix_at_fatal_write", "counted_write.rs", "counted_write", "write_counted",
     "Step::Failed => { return (false,offset); }", "Step::Failed => { return (false,0); }"),
]


def verify(work):
    previous = runpy.run_path(str(PARENT/"check.py"))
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
        raise ValueError(f"changed continuation sources: {changed}")
    for path in (parent,HERE/"check.py",HERE/"stage.py",HERE/"physical.rs"):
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
        error = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)",output,re.M)
        if code!=1 or not error or re.search(r"^error\[E|resource limit|timed out|internal error",output,re.M|re.I):
            raise ValueError(f"{label}: {output[-4000:]}")
        rejected.append({"mutation":label,"target":f"{module}::{fn}","error":error[1]})
    changed = [name for name,h in pins.items() if sha(ROOT/name)!=h]
    if changed:
        raise ValueError(f"source changed during verification: {changed}")
    return {"verified":{"boundary":n,**closure["verified"],"native_continuation_publication":count},
            "strict_flags":["--no-cheating","--compile"], "toolchain":identity,"inputs_sha256":pins,
            "staged_endpoint_sha256":{str(p.relative_to(lib.parent)):sha(p) for p in lib.parent.rglob("*.rs")},
            "semantic_controls":rejected,"fresh_exports_sha256":{**closure["exports_sha256"],**{
                name:sha(boundary/name) for name in ("confined_boundary.vir","libconfined_boundary.rlib")}}}


if __name__=="__main__":
    with tempfile.TemporaryDirectory(prefix="physical-publication-") as tmp:
        print(json.dumps(verify(Path(tmp)),indent=2,sort_keys=True))
