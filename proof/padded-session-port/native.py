"""Replay tagged reads with a live local test CA and separate retained Snow handshakes."""
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
ROOT=PROOF.parent


def check(work):
    native=runpy.run_path(str(PROOF/"padded-simulator-reader/native.py"))
    sha=lambda p:native["digest"](p.read_bytes())
    receipts=[PROOF/"padded-simulator-reader/native-evidence.json",PROOF/"padded-simulator-session/evidence.json",
              PROOF/"padded-simulator-port/evidence.json",PROOF/"padded-profile-replay/evidence.json"]
    files=[HERE/"native.py",HERE/"native.rs",PROOF/"padded-simulator-reader/native.py",*receipts]
    for p in receipts:
        data=json.loads(p.read_bytes())
        for n,h in data.get("inputs_sha256",data.get("source_sha256",{})).items():
            if sha(ROOT/n)!=h:raise ValueError(n)
    if native["traffic"](work)!=json.loads(receipts[0].read_bytes())["local_noise"]:
        raise ValueError("baseline native traffic")
    src=work/"tee/boundary/src"
    offer=runpy.run_path(str(PROOF/"padded-simulator-offer/check.py"))
    files+=offer['stage_provider'](src)
    def source(relative):
        path=PROOF/relative;files.append(path);return path.read_text()
    def install(name,text):
        out=src/name;out.parent.mkdir(parents=True,exist_ok=True);out.write_text(text)
    def suffix(name,text):
        with (src/name).open("a") as f:f.write("\n"+text+"\n")
    def section(text,start,end):
        if text.count(start)!=1 or text.count(end)!=1:raise ValueError(start)
        return text[text.index(start):text.index(end)]
    install("activation.rs",source("padded-simulator-activation/activation.rs").replace(
        "pub fn routed(","#[cfg(verus_keep_ghost)]\npub fn routed(")+"\nuse alloc::vec::Vec;\n"+
        source("padded-simulator-session/buffer.in")+source("padded-simulator-port/accessor.rs"))
    suffix("client.rs",source("padded-simulator-session/client.in"))
    suffix("provider.rs","use alloc::{vec,vec::Vec};")
    flight=source("padded-simulator-flights/flights.rs").replace("use roster::{read,stopped,routing as r};","use roster::read;")
    install("flights.rs",flight+"\nuse alloc::vec::Vec;pub mod session;\n")
    session=source("padded-simulator-session/session.rs").replace("use roster::{Direction,stock,workers,two,product::rows,second_mix};","")
    session=session.replace(",operands,slots};","};")
    install("flights/session.rs",session+"\npub mod lane;\n")
    install("flights/session/lane.rs",source("padded-session-port/lane.rs"))
    port=source("padded-simulator-port/port.rs")
    text="use vstd::prelude::*;use alloc::vec::Vec;use crate::activation::Buffer;verus!{\n"
    text+=section(port,"#[derive(Clone,Copy","pub open spec fn offer")
    text+=section(port,"fn copy(bytes","pub fn flight(")+section(port,"pub fn app(","pub fn issue<")+"}"
    install("port.rs",text)
    install("read.rs",source("padded-adaptive-read/read.rs")+"\nuse alloc::vec::Vec;\n")
    suffix("lib.rs","pub mod activation;pub mod provider;pub mod flights;pub mod read;pub mod port;")
    tests=work/"tee/tests"
    shutil.copyfile(HERE/"native.rs",tests/"session_lane.rs")
    fixture=PROOF/"padded-profile-replay"
    peer=source("padded-profile-replay/peer.rs")
    (tests/"local_authority.in").write_text(section(peer,"fn hex(","impl EvidenceVerifier for TestAuthority"))
    setup=runpy.run_path(str(fixture/"check.py"));setup["credentials"](work)
    env={**os.environ,"ISSUER":str(fixture/"issuer.py"),"VERIFY_ADAPTER":str(setup["AUTH"]/"issuer_offer_origin_fixture.py"),
         "FIXTURE_ROOT":str(work/"root"),"FIXTURE_LEAF":str(work/"leaf"),"CARGO_BUILD_JOBS":"1"}
    cmd=["cargo","test","--offline","--locked","--manifest-path",work/"tee/Cargo.toml","-p","confined-tee","--test","session_lane","--","--nocapture"]
    p=subprocess.run(cmd,cwd=work,env=env,text=True,capture_output=True,timeout=600)
    expected="approved=2 refused_policy=1 short_flights=2 crossed_ciphertext=refused receipts=36,36"
    if p.returncode or expected not in p.stdout.splitlines() or "1 passed" not in p.stdout:raise ValueError("\n".join(line for line in p.stderr.splitlines() if "error" in line)+p.stderr[-6500:]+p.stdout)
    files += [ROOT/"tee/src/channel.rs",fixture/"issuer.py",fixture/"check.py",setup["AUTH"]/"issuer_offer_origin_fixture.py",
              PROOF/"padded-simulator-offer/check.py"]
    return dict(result=expected,inputs_sha256={str(f.relative_to(ROOT)):sha(f) for f in files})


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp: print(json.dumps(check(Path(tmp)),indent=2,sort_keys=True))
