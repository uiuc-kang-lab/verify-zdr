"""Verify the exchange that owns outstanding submissions and the addressed receipt registry."""
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PROOF=HERE.parent
parent_spec=importlib.util.spec_from_file_location("submission_check",PROOF/"padded-private-submission/check.py")
parent=importlib.util.module_from_spec(parent_spec)
parent_spec.loader.exec_module(parent)
sha=parent.request_proof.parent.sha


def stage(exports,work):
    lib,pins=parent.request_proof.stage(exports,work)
    parent.install(lib)
    for directory in ["padded-private-submission","padded-return-registry"]:
        receipt=PROOF/directory/"evidence.json"
        for name,expected in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if sha(ROOT/name)!=expected: raise ValueError(name)
        pins.append(receipt)
    registry=PROOF/"padded-return-registry/registry.rs"
    text=registry.read_text()
    # Forward lengths derived from the existing Vec mutation. The enrollment
    # appends exactly one seat. Install and completion do not resize the table.
    for anchor,claim in [
        ("ensures final(self).valid(),final(self).ready(a)","final(self).seats().len()==old(self).seats().len()+1"),
        ("ensures final(self).valid(),rejected.is_none()","final(self).seats().len()==old(self).seats().len()"),
        ("ensures final(self).valid(),!final(self).pending(a)","final(self).seats().len()==old(self).seats().len()"),
    ]:
        if text.count(anchor)!=1: raise ValueError(anchor)
        text=text.replace(anchor,anchor.replace("ensures ","ensures "+claim+","))
    article=lib.with_name("registry.rs")
    article.write_text(text+"\n"+(HERE/"exchange.rs").read_text().replace("//!","//",1))
    with lib.open("a") as f: f.write("pub mod registry;\n")
    return lib,article,[*pins,registry,HERE/"check.py",HERE/"exchange.rs"]


def verify(exports,work):
    lib,article,pins=stage(exports,work)
    hashes={str(p.relative_to(ROOT)):sha(p) for p in pins}
    flags=[os.environ["ZDR_VERUS"],"--num-threads","1","--rlimit","50","--triggers-mode","silent",
           "--import",f"confined_boundary={exports}/confined_boundary.vir","--extern",
           f"confined_boundary={exports}/libconfined_boundary.rlib","--crate-type","rlib"]
    def run(opts):
        return subprocess.run([*flags,*opts,lib],cwd=work,text=True,capture_output=True,timeout=350)
    good=run(["--no-cheating","--compile"])
    count=re.search(r"verification results:: (\d+) verified, 0 errors",good.stdout)
    if good.returncode or not count: raise ValueError(good.stdout+good.stderr)
    source=article.read_text()
    controls=[
        ("exchange_pending_attempt","Exchange::publish","o.address.context!=a.context || o.address.attempt!=a.attempt{return false;}","o.address.context!=a.context{return false;}"),
        ("enroll_replacement_socket","Exchange::enroll","submission::submit(a,c,body)","submission::submit(Address{socket:0,..a},c,body)"),
        ("poll_another_socket","Exchange::poll","self.registry.complete::<I,D>(a,io,frame","self.registry.complete::<I,D>(Address{socket:0,..a},io,frame"),
    ]
    for name,fn,before,after in controls:
        if source.count(before)!=1: raise ValueError(name)
        article.write_text(source.replace(before,after))
        bad=run(["--verify-only-module","registry","--verify-function",fn])
        if bad.returncode!=1 or not re.search("error: (assertion failed|postcondition not satisfied|precondition not satisfied)",bad.stderr):
            raise ValueError(name+bad.stdout+bad.stderr)
    if any(sha(ROOT/f)!=h for f,h in hashes.items()): raise ValueError("changed inputs")
    return dict(verified=int(count[1]),rejected_changes=[c[0] for c in controls],inputs_sha256=hashes)


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(verify(Path(sys.argv[1]).resolve(),Path(tmp)),sort_keys=True,indent=2))
