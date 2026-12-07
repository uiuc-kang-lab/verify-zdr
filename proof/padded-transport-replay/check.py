"""Run local experimental padding over the checked NK channel with the locked tee dependencies."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def check():
    inputs=[HERE/"check.py",HERE/"replay.rs",ROOT/"proof/padded-record/codec.rs",ROOT/"tee/Cargo.lock",
            ROOT/"tee/Cargo.toml",ROOT/"tee/boundary/Cargo.toml",ROOT/"tee/src/noise.rs",ROOT/"tee/src/wire.rs",
            ROOT/"tee/boundary/src/noise_nk.rs",ROOT/"tee/boundary/src/composition.rs",ROOT/"tee/boundary/src/records.rs",
            ROOT/"tee/boundary/src/lib.rs",ROOT/"tee/nitro/src/protocol.rs",ROOT/"tee/boundary/src/effects.rs"]
    qualifier=ROOT/"proof/padded-record/evidence.json"
    if json.loads(qualifier.read_bytes())["codec_sha256"]!=sha(ROOT/"proof/padded-record/codec.rs"):
        raise ValueError("different formally qualified codec")
    inputs.append(qualifier)
    pins={str(p.relative_to(ROOT)):sha(p) for p in inputs}
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        for item in ["Cargo.toml","src","examples",".tools"]:
            (work/item).symlink_to(ROOT/item)
        tee=work/"tee"
        shutil.copytree(ROOT/"tee",tee,ignore=shutil.ignore_patterns("target",".git","release"))
        # The standalone codec uses the std prelude. The staged boundary is
        # no_std and already declares extern crate alloc.
        staged_codec=tee/"boundary/src/padded_record.rs"
        staged_codec.write_bytes((ROOT/"proof/padded-record/codec.rs").read_bytes()+b"\nuse alloc::vec::Vec;\n")
        with (tee/"boundary/src/lib.rs").open("a") as lib:
            lib.write("\npub mod padded_record;\n")
        shutil.copyfile(HERE/"replay.rs",tee/"tests/padded_local.rs")
        # This adapter is private to the Nitro protocol module. Compile its
        # original definition in the fixture without opening the production API.
        protocol=(ROOT/"tee/nitro/src/protocol.rs").read_text()
        begin=protocol.index("struct ReceiptHash;")
        end=protocol.index("\n}",begin)+2
        (tee/"tests/receipt_hash.in").write_text(protocol[begin:end])
        proc=subprocess.run(["cargo","test","--offline","--locked","--release","--manifest-path",tee/"Cargo.toml",
                             "-p","confined-tee","--test","padded_local","--","--nocapture"],
                            cwd=work,env={**os.environ,"CARGO_BUILD_JOBS":"1"},capture_output=True,text=True,timeout=600)
        if proc.returncode:
            raise RuntimeError(proc.stderr+proc.stdout)
        events=[x.split("PADDED_REPLAY ",1)[1] for x in proc.stdout.splitlines() if "PADDED_REPLAY " in x]
        if len(events)!=3 or "1 passed" not in proc.stdout or pins!={str(p.relative_to(ROOT)):sha(p) for p in inputs}:
            raise ValueError(proc.stdout)
    return {"scope":"Local experimental authenticated padded transport","events":events,"source_sha256":pins}

if __name__=="__main__":
    print(json.dumps(check(),indent=2,sort_keys=True))
