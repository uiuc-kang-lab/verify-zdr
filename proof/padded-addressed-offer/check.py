"""Check the V2 reached issue reply against the padded client's original decoder."""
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
PROOF=HERE.parent
ROOT=PROOF.parent
V2=PROOF/"shared-responder-v2"


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def check(exports,work):
    stager=PROOF/"padded-approved-session/stage.py"
    prior=PROOF/"padded-offer-stop/evidence.json"
    game=PROOF/"padded-stopped-handshake-game/evidence.json"
    lock=V2/"late-private-qualified-exports.json"
    base=PROOF/"padded-packet-submission/evidence.json"
    tool=Path(os.environ["ZDR_VERUS"]).resolve()
    for receipt in (prior,game):
        for name,pin in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if sha(ROOT/name)!=pin:raise ValueError(name)
    for name,pin in json.loads(base.read_bytes())["tools_sha256"].items():
        if sha(tool.parent/name)!=pin:raise ValueError(name)
    libs=("confined_boundary","query_driver","issued_inputs","issued_outputs","wire_origin","application_frame")
    deps=[]
    for libname in libs:
        for name,flag in ((libname+".vir","--import"),("lib"+libname+".rlib","--extern")):
            if sha(exports/name)!=json.loads(lock.read_bytes())[name]:raise ValueError(name)
            deps.extend([flag,f"{libname}={exports/name}"])
    spec=importlib.util.spec_from_file_location("endpoint",stager)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    original=(ROOT/"tee/boundary/src/effects.rs").read_text()
    calls=("let length=match read_frame(io,offer_buffer,176+16384)",
           "match client::approve(primitives,expected,nonce,&offer_buffer[..length],&mut first)")
    if any(original.count(c)!=1 for c in calls) or original.index(calls[0])>original.index(calls[1]):
        raise ValueError("candidate connection changed")
    lib=module.stage(work)
    with lib.open("a") as f:f.write("pub mod read; pub mod stopped; pub mod addressed;\n")
    adaptive=PROOF/"padded-adaptive-read/read.rs"
    stopped=PROOF/"padded-stopped-handshake-game/stopped.rs"
    read=adaptive.read_text().split("pub proof fn saturated(",1)[0]+"}\n"
    lib.with_name("read.rs").write_text(read)
    # The isolated interface keeps the application's unused continuation result generic.
    s=stopped.read_text()
    s=s[s.index("pub type Bytes="):s.index("pub open spec fn first_read(")]
    s=s.replace("struct Policy {","struct Policy<C> {").replace("->d::Context","->C").replace("fn offered(policy:Policy,","fn offered<C>(policy:Policy<C>,").replace("fn accept(policy:Policy,","fn accept<C>(policy:Policy<C>,").replace("e::Point","[u8;32]")
    lib.with_name("stopped.rs").write_text("use crate::read;use confined_boundary::effects;use vstd::prelude::*;verus! {\n"+s+"}\n")
    path=lib.with_name("addressed.rs")
    source=(HERE/path.name).read_text()
    path.write_text(source)
    flags=[tool,"--num-threads","1","--edition","2021","--triggers-mode","silent","--rlimit","8",
           "--crate-type","rlib","-L",f"dependency={exports}",*deps]
    def run(options):
        return subprocess.run([*flags,*options,lib],cwd=work,text=True,capture_output=True,timeout=300)
    good=run(["--no-cheating","--compile"])
    count=re.search(r"verification results:: (\d+) verified, 0 errors",good.stdout)
    if good.returncode or not count:raise ValueError(good.stdout+good.stderr)
    mutations=[("wrong_relay_address","source","e.address==issued_inputs::replica(s.at)","e.address==query_driver::Address::Root"),
               ("empty_means_absent","decode","==Some(Seq::<u8>::empty())","==None"),
               ("replace_exact_socket_supply_with_count","receive",
                "final(io).received()==old(io).received()+h.offer.unwrap()",
                "final(io).received().len()==old(io).received().len()+h.offer.unwrap().len()"),
               ("change_approval_nonce","receive","approve(primitives,expected,nonce,","approve(primitives,expected,&[0;32],")]
    for name,method,a,b in mutations:
        if source.count(a)!=1:raise ValueError(a)
        path.write_text(source.replace(a,b))
        bad=run(["--verify-only-module","addressed","--verify-function",method])
        if bad.returncode!=1 or not re.search(r"error: (postcondition not satisfied|assertion failed|precondition not satisfied)",bad.stderr):
            raise ValueError(name+bad.stdout+bad.stderr)
    inputs=[HERE/"check.py",HERE/path.name,lock,game,prior,base,stager,stopped,adaptive,V2/"issued_public.rs",V2/"issued_outputs.rs",
            ROOT/"tee/boundary/src/effects.rs",ROOT/"tee/boundary/src/client.rs"]
    return dict(strict_verified=int(count[1]),rejected_changes=[m[0] for m in mutations],
                inputs_sha256={str(p.relative_to(ROOT)):sha(p) for p in inputs})


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(work)),sort_keys=True,indent=2))
