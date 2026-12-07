"""Prove the observation projection for the labeled socket pool."""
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
    read=PROOF/"padded-adaptive-read/read.rs"
    for folder in [stop.HERE,read.parent]:
        receipt=folder/"evidence.json"
        for n,h in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if sha(ROOT/n)!=h:raise ValueError(n)
        pins.append(receipt)
    article=lib.with_name("request_observer.rs")
    source=(HERE/"observer.rs").read_text();article.write_text(source)
    lib.with_name("adaptive_read.rs").write_bytes(read.read_bytes())
    with lib.open("a") as f:f.write("pub mod adaptive_read;\n")
    with lib.with_name("socket_route.rs").open("a") as f:f.write('#[path="request_observer.rs"] pub mod observer;\n')
    pins += [HERE/"check.py",HERE/"observer.rs",read,stop.HERE/"check.py",stop.HERE/"trace.rs"]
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
        ("declare_all_full_writes_successful","reached","n==f.len() && (p.write_return)(h,sent)","n==f.len()"),
        ("hide_flush_error","reached","flush:Some(false),read:None","flush:Some(true),read:None"),
        ("reveal_unread_supply_suffix","reached","received:available.take(k as int)","received:available"),
    ]
    for name,fn,a,b in changes:
        article.write_text(stop.once(source,a,b))
        bad=run(["--verify-only-module","socket_route::observer","--verify-function",fn])
        if bad.returncode!=1 or not re.search("error: (postcondition not satisfied|assertion failed)",bad.stderr):
            raise ValueError(name+bad.stdout+bad.stderr)
    if any(sha(ROOT/n)!=h for n,h in hashes.items()):raise ValueError("changed input")
    return dict(verified=int(count[1]),rejected_changes=[x[0] for x in changes],inputs_sha256=hashes)


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(tmp)),indent=2,sort_keys=True))
