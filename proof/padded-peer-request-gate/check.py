"""Verify both addressed peer-request cuts in the same original socket pool."""
import hashlib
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
spec=importlib.util.spec_from_file_location("request_stop",PROOF/"padded-socket-request-stop/check.py")
stop=importlib.util.module_from_spec(spec)
spec.loader.exec_module(stop)
sha=stop.sha


def check(exports,work):
    lib,_,pins=stop.prior.stage(exports,work)
    stop.install(lib)
    receipt=stop.HERE/"evidence.json"
    for n,h in json.loads(receipt.read_bytes())["inputs_sha256"].items():
        if sha(ROOT/n)!=h:raise ValueError(n)
    article=lib.with_name("peer_gate.rs")
    source=(HERE/"gate.rs").read_text();article.write_text(source)
    with lib.with_name("socket_route.rs").open("a") as f:
        f.write('#[cfg(verus_keep_ghost)] #[path="peer_gate.rs"] pub mod peer_gate;\n')
    comp=lib.with_name("socket_completion.rs")
    body=comp.read_text()
    body=stop.once(body,"pub struct Run<I:Io,J:Io>{route:","pub struct Run<I:Io,J:Io>{snapshot:Ghost<Route<I,J>>,route:")
    body=stop.once(body,"    pub closed spec fn stopped_route","    pub closed spec fn request_snapshot(&self)->Route<I,J>{self.snapshot@}\n    pub closed spec fn stopped_route")
    body=stop.once(body,"        traffic::<I,J,D>(r,out),","        super::peer_gate::attached(r,out),\n        traffic::<I,J,D>(r,out),")
    body=stop.once(body,"                &&& traffic::<I,J,D>(r,v)","                &&& super::peer_gate::attached(r,v)\n                &&& traffic::<I,J,D>(r,v)")
    body=stop.once(body,"    if !r.transfer(&mut request){","    let ok=r.transfer(&mut request);\n    let snapshot=Ghost(r);\n    if !ok{")
    if body.count("Run{route:r,")!=8:raise ValueError("run constructors")
    comp.write_text(body.replace("Run{route:r,","Run{snapshot,route:r,"))
    pins += [receipt,HERE/"check.py",HERE/"gate.rs",stop.HERE/"check.py",stop.HERE/"trace.rs"]
    hashes={str(p.relative_to(ROOT)):sha(p) for p in pins}
    flags=[os.environ["ZDR_VERUS"],"--num-threads","1","--rlimit","50","--triggers-mode","silent",
           "--import",f"confined_boundary={exports}/confined_boundary.vir","--extern",
           f"confined_boundary={exports}/libconfined_boundary.rlib","--crate-type","rlib"]
    def run(opts):
        return subprocess.run([*flags,*opts,lib],cwd=work,text=True,capture_output=True,timeout=350)
    good=run(["--no-cheating","--compile"])
    count=re.search(r"verification results:: (\d+) verified, 0 errors",good.stdout)
    if good.returncode or not count:raise ValueError(good.stdout+good.stderr)
    changes=[
        ("flip_gate_decision","let permit=seen.len()==a_prefix.len()","let permit=seen.len()!=a_prefix.len()"),
        ("report_delivered_count_as_requested_width","Call::Read(16425,seen,permit)","Call::Read(seen.len(),seen,permit)"),
        ("count_unread_suffix","seen==b.wire().take(11)","seen==b.wire()"),
    ]
    for name,a,b in changes:
        article.write_text(stop.once(source,a,b))
        bad=run(["--verify-only-module","socket_route::peer_gate","--verify-function","peer_read"])
        if bad.returncode!=1 or not re.search("error: (postcondition not satisfied|assertion failed)",bad.stderr):
            raise ValueError(name+bad.stdout+bad.stderr)
    if any(sha(ROOT/n)!=h for n,h in hashes.items()):raise ValueError("changed input")
    return dict(verified=int(count[1]),rejected_changes=[x[0] for x in changes],inputs_sha256=hashes)


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(tmp)),indent=2,sort_keys=True))
