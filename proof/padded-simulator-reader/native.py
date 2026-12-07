"""Execute the public decision on each saved addressed TCP read and compare every byte."""
import base64
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check(work):
    joint = PROOF / "padded-joint-schedule"
    capture_path = joint / "replay-evidence.json"
    subprocess.run(["python3", "-B", joint / "replay.py", "--check-capture", capture_path],
                   check=True, capture_output=True)
    capture = json.loads(capture_path.read_bytes())["capture"]
    stream = [[base64.b64decode(f, validate=True) for f in row["frames_base64"]]
              for row in capture["stream_audit"]]
    for worker, frames in enumerate(stream):
        for phase, data in enumerate(frames):
            (work / f"{worker}-{phase}").write_bytes(data)
    actions = capture["public_log"]
    commands = [" ".join(str(row[k]) for k in ("op", "worker", "budget") if k in row) for row in actions]
    compiler = Path(subprocess.check_output(["rustup", "which", "rustc"], text=True).strip())
    toolkit = Path(os.environ["ZDR_VERUS"]).resolve().parent
    vstd = toolkit / "libvstd.rlib"
    tool_receipt = PROOF / "padded-packet-submission/evidence.json"
    tools = json.loads(tool_receipt.read_bytes())
    if digest(vstd.read_bytes()) != tools["tools_sha256"][vstd.name] or digest(compiler.read_bytes()) != tools["rustc_sha256"]:
        raise ValueError("compiler/toolkit mismatch")
    exe = work / "native"
    subprocess.run([compiler, "--edition=2021", "-L", f"dependency={toolkit}",
                    "--extern", f"vstd={vstd}", HERE / "native.rs", "-o", exe], check=True)
    returned = subprocess.check_output([exe, work], input=("\n".join(commands)+"\n").encode())
    offset = 0
    reads = []
    for action, row in enumerate(actions, 1):
        if row["op"] != "read":
            continue
        local, short, n = struct.unpack_from(">BBI", returned, offset)
        offset += 6
        data = returned[offset:offset+n]
        offset += n
        frame = stream[row["worker"]][row["phase"]]
        expected = frame[row["offset"]:row["offset"]+row["budget"]]
        if (data != expected or n != row["received"] or digest(data) != row["sha256"]
                or short != row["short"] or local != (action in (13, 18))):
            raise ValueError(f"action {action}")
        reads.append(dict(action=action,worker=row["worker"],phase=row["phase"],bytes=n,
                          source="local_end" if local else "capture_fallback",short=bool(short)))
    if offset != len(returned) or len(reads) != 16 or len(actions) != 22:
        raise ValueError("action or byte count mismatch")
    files = [HERE / "driver.rs", HERE / "native.rs", HERE / "native.py", joint / "replay.py", capture_path, tool_receipt]
    return dict(actions=len(actions), reads=reads, checked_bytes=sum(r["bytes"] for r in reads),
                arrival_order="captured public log", probes=["missing worker", "zero budget precedes missing and end",
                "finished workers", "both directions: header cuts 0 through 4", "truncated body",
                "cursor mismatch", "overlong body", "maximum u32 header", "empty payload", "self-consistent forged short header reports end"],
                inputs_sha256={str(p.relative_to(ROOT)):digest(p.read_bytes()) for p in files})


def traffic(work):
    # Stage the existing no_std boundary as its own crate. The only adjustments
    # to the article sources are alloc prelude names and erased spec imports.
    for name in ["Cargo.toml","src","examples",".tools"]:
        (work/name).symlink_to(ROOT/name)
    tee=work/"tee"
    shutil.copytree(ROOT/"tee",tee,ignore=shutil.ignore_patterns("target",".git","release"))
    src=tee/"boundary/src"
    files=[PROOF/"padded-simulator-traffic/evidence.json",ROOT/"tee/src/noise.rs",
           ROOT/"tee/nitro/src/protocol.rs",ROOT/"tee/Cargo.lock",ROOT/"tee/Cargo.toml",
           ROOT/"tee/boundary/src/noise_nk.rs",ROOT/"tee/boundary/src/lib.rs"]
    for k,v in json.loads(files[0].read_bytes())["inputs_sha256"].items():
        if digest((ROOT/k).read_bytes())!=v:
            raise ValueError(k)
    sources=[("padded-record/codec.rs",src.parent/"padded-record/codec.rs","use alloc::vec::Vec;"),
             ("padded-packet-submission/submission.rs",src/"operands.rs","use alloc::{vec,vec::Vec};\npub mod stock;"),
             ("padded-stock-operands/stock.rs",src/"operands/stock.rs","use alloc::{vec,vec::Vec};"),
             ("padded-channel-operations/operations.rs",src/"operations.rs",""),
             ("padded-delivery-receipt/receipt.rs",src/"receipt.rs",""),
             ("padded-simulator-traffic/generator.rs",src/"generator.rs","use alloc::{vec,vec::Vec};")]
    for name,path,prelude in sources:
        path.parent.mkdir(exist_ok=True)
        data=(PROOF/name).read_text()
        if name.endswith("/stock.rs"):
            old="use super::{codec,Direction,response,admitted};"
            if data.count(old)!=1: raise ValueError("stock imports")
            data=data.replace(old,"use super::{codec,Direction};\n#[cfg(verus_keep_ghost)] use super::{response,admitted};")
        path.write_text(data+"\n"+prelude+"\n")
        files.append(PROOF/name)
    with (src/"lib.rs").open("a") as f:
        f.write("\nextern crate self as roster; extern crate self as confined_boundary;\n"
                "pub mod operands;pub use operands::{stock,Direction};pub mod generator;pub mod receipt;pub mod operations;\n")
    tests=tee/"tests"
    for name in ["native.rs","driver.rs"]:
        shutil.copyfile(HERE/name,tests/name)
    protocol=(ROOT/"tee/nitro/src/protocol.rs").read_text()
    begin=protocol.index("struct ReceiptHash;")
    (tests/"receipt_hash.in").write_text(protocol[begin:protocol.index("\n}",begin)+2])
    p=subprocess.run(["cargo","test","--offline","--locked","--manifest-path",tee/"Cargo.toml",
                     "-p","confined-tee","--test","native","--","--nocapture"],cwd=work,
                     env={**os.environ,"CARGO_BUILD_JOBS":"1"},capture_output=True,text=True,timeout=600)
    line="complete=36 short_receipt=35 tampered_request=refused tampered_response=0 wrong_session=refused authenticated_nonstock=refused"
    if p.returncode or line not in p.stdout.splitlines() or "1 passed" not in p.stdout:
        raise ValueError(p.stderr[-5500:]+p.stdout)
    return dict(result=line,inputs_sha256={str(p.relative_to(ROOT)):digest(p.read_bytes()) for p in files})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp);record=check(work);record["local_noise"]=traffic(work)
        for section in [record,record["local_noise"]]:
            for name,pin in section["inputs_sha256"].items():
                if digest((ROOT/name).read_bytes())!=pin:
                    raise ValueError(f"source changed during replay: {name}")
        print(json.dumps(record,sort_keys=True,indent=2))
