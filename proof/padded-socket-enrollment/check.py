"""Qualify socket-owned approvals, issued handshakes and registry admission."""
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


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    obj=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj


exchange=load("exchange_checker",PROOF/"padded-enrolled-exchange/check.py")
service=load("qualified_startup",PROOF/"padded-service-handshake/check.py")
sha=exchange.sha


def install(lib):
    client,server=(HERE/"projections.rs").read_text().split("// SERVICE")
    for name,addition in [("client",client),("server",server+"\n"+(service.HERE/"fields.rs").read_text())]:
        p=lib.with_name(name+".rs")
        s=p.read_text()
        if name=="client":
            old="Some(r) => r.valid() && accepted::<P>"
            if s.count(old)!=1: raise ValueError(old)
            s=s.replace(old,"Some(r) => r.valid() && r.first()==final(first)@ && accepted::<P>")
        p.write_text(s+"\n"+addition)
    code=service.extract()
    capture="let session=started.public_session();\n    "
    code=service.once(code,"let mut first=",capture+"let mut first=")
    article=lib.with_name("socket_route.rs")
    article.write_text(service.once((HERE/"socket.rs").read_text(),"// QUALIFIED_SERVICE_HANDSHAKE",code))
    with lib.open("a") as f:f.write("pub mod socket_route;\n")
    return article


def verify(exports,work):
    lib,_,pins=exchange.stage(exports,work)
    article=install(lib)
    for src in [service.HERE,PROOF/"padded-enrolled-exchange"]:
        receipt=src/"evidence.json"
        for n,h in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if sha(ROOT/n)!=h: raise ValueError(n)
        pins.append(receipt)
    pins.extend([HERE/"check.py",HERE/"socket.rs",HERE/"projections.rs",service.HERE/"check.py",exchange.HERE/"check.py"])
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
        ("ignore_second_flight","Witness::agrees","&& policy::same_bytes(&self.second,&b.second)",""),
        ("skip_socket_pair_check","enroll","if !c.w.agrees(&s.w)","if false"),
        ("skip_received_request_comparison","Route::transfer","policy::same_bytes(received,&self.frame)","true"),
    ]
    source=article.read_text()
    for name,fn,before,after in changes:
        article.write_text(service.once(source,before,after))
        bad=run(["--verify-only-module","socket_route","--verify-function",fn])
        if bad.returncode!=1 or not re.search("error: (assertion failed|postcondition not satisfied|precondition not satisfied)",bad.stderr):
            raise ValueError(name+bad.stdout+bad.stderr)
    if any(sha(ROOT/n)!=h for n,h in hashes.items()):raise ValueError("changed proof input")
    return dict(verified=int(count[1]),rejected_changes=[c[0] for c in changes],inputs_sha256=hashes)


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(verify(Path(sys.argv[1]).resolve(),Path(tmp)),sort_keys=True,indent=2))
