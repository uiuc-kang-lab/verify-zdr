"""Join a signed stopped-receipt session to the source receipt observation."""
import argparse
import hashlib
import json
import os
import runpy
from pathlib import Path
import subprocess
import tempfile

import relay_session
import replay_session as session

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE/"receipt-cut-session"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_prefix(work):
    driver = runpy.run_path(str(HERE.parent/"padded-vm2-interruption-proof/check.py"))
    exports,count = driver["boundary"](work,Path(os.environ["ZDR_VERUS"]).resolve())
    files = ("confined_boundary.vir","libconfined_boundary.rlib")
    inputs = [(HERE.parent/"padded-receipt-read/observation.rs").read_text(), (HERE/"receipt_prefix.rs").read_text()]
    source = "use vstd::prelude::*; use confined_boundary::{offer,effects};\nverus! {\n"+"\n".join(inputs)+"\n}"
    path = work/"prefix.rs"
    path.write_text(source)
    cmd = [os.environ["ZDR_VERUS"],"--edition=2021","--crate-type","lib","--crate-name","receipt_prefix",
           "--no-cheating","--num-threads","1","--triggers-mode","silent",
           "--import",f"confined_boundary={exports/files[0]}","--extern",f"confined_boundary={exports/files[1]}",path]
    log = subprocess.check_output(cmd,cwd=work,text=True)
    if "4 verified, 0 errors" not in log:
        raise ValueError("receipt prefix verification incomplete: "+log)
    path.write_text(source.replace("digest,read==36","digest,written==36"))
    negative = subprocess.run(cmd,cwd=work,capture_output=True,text=True)
    if negative.returncode==0 or "postcondition not satisfied" not in negative.stderr+negative.stdout:
        raise ValueError("missing writer-completion negative control")
    return count


def replay(verifier):
    pin = json.loads((HERE/"build-evidence.json").read_bytes())["offer_verifier_build"]["verifier_sha256"]
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        boundary_count = verify_prefix(work)
        issuer = work/"issuer"
        issuer.mkdir()
        record = session.replay(issuer,verifier,pin,session.observer(issuer),ARCHIVE)
    measured = json.loads((HERE/"receipt-confirm-evidence.json").read_bytes())
    policy = json.loads((ARCHIVE/"policy.json").read_bytes())
    if measured["service_sha256"]!=policy["manifest"]["executable_sha256"] or any(
            sha(HERE/name)!=h for name,h in measured["inputs_sha256"].items()):
        raise ValueError("different measured confirmation contract")
    traces = relay_session.transfers(ARCHIVE,record["cid"],35)
    try:
        relay_session.transfers(ARCHIVE,record["cid"],36)
    except ValueError as error:
        if str(error)!="relay bytes or EOF differ from the public exchange":
            raise
    else:
        raise ValueError("accepted an unobserved complete receipt")
    frames = session.returns.frames((ARCHIVE/"public-frames.bin").read_bytes())
    previous = sum(len(bytes.fromhex(f["wire_hex"])) for f in frames[:6] if f["direction"]=="client-to-service")
    sent = sum(n for call,_,n in traces["client-to-service"] if call=="sendto")-previous
    size = len(bytes.fromhex(frames[-1]["wire_hex"]))
    if (size,sent)!=(36,35):
        raise ValueError("different final receipt extents")
    sources = ("receipt_cut.py","host_capture.py","capture.py","relay_session.py","replay_receipt_cut.py",
               "replay_session.py","receipt_prefix.rs","../padded-receipt-read/observation.rs",
               "receipt-confirm-evidence.json","../padded-vm2-interruption-proof/check.py")
    return dict(session=record,observed_client_receipt_bytes=size,vsock_accepted_receipt_bytes=sent,
                service_read_upper_bound=sent,confirmed_on_return=False,boundary_verified=boundary_count,verified_prefix_lemmas=4,
                rejected_controls=["full receipt forwarded","writer completion implies confirmation"],
                inputs_sha256={name:sha(HERE/name) for name in sources})


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("verifier",type=Path)
    args=p.parse_args()
    print(json.dumps(replay(args.verifier.resolve()),indent=2))
