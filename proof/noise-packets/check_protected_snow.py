"""Exercise both protected endpoint receivers against a separately derived Noise transcript."""
import argparse
import json
import os
import shutil
import tempfile
from pathlib import Path

from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305

import check_protected_receipt_work as joined
import check_snow_traffic as snow
from check_executable_observer import capture, sha
from check_application_scheduler import check_hash

HERE, ROOT = joined.HERE, joined.ROOT
PROOF = HERE / "protected_receipt_work_evidence.json"
BACKEND = HERE / "snow_traffic_evidence.json"
CASES = ["Complete", "Cancelled", "ForeignServiceKey", "WrongClientCounter", "AuthenticatedOtherId", "FailedReceiptFlush",
         "ShortReceipt", "MismatchedReceipt"]


def reference():
    first, second, (receive, send) = snow.handshake(0, 0)
    _, _, (foreign, _) = snow.handshake(1, 0)
    owner = b"client-A"
    request = b"ZNR1\0\0\0\x02question0"
    body = b"answer0"

    def frame(data):
        return len(data).to_bytes(4, "big") + data

    def seal(key, data):
        return ChaCha20Poly1305(key).encrypt(bytes(12), data, b"")

    complete = seal(send, b"\x02" + owner + b"\0" + body)
    cancelled = seal(send, b"\x02" + owner + b"\x02")
    return {
        "FIRST": frame(first), "SECOND": frame(second),
        "RECEIVE_KEY": receive, "SEND_KEY": send, "FOREIGN_RECEIVE_KEY": foreign,
        "ID": owner, "ANSWER": body, "REQUEST_BODY": request,
        "REQUEST": frame(seal(receive, b"\x01" + owner + request)),
        "COMPLETE": frame(complete), "CANCELLED": frame(cancelled),
        "COMPLETE_RECEIPT": frame(snow.digest(complete)), "CANCEL_RECEIPT": frame(snow.digest(cancelled)),
        "OTHER_ID": frame(seal(send, b"\x02client-B\0" + body)),
    }


def check(work, verus, rustc, cargo):
    check_hash(PROOF, "d589d7b87b59f4e31c6b7d624a2fc65979602903a720947971b84340ba587667")
    check_hash(BACKEND, "d4020298e7fbfb81947f6a7e79f5d4fe16091472793a47c722f2323cd797ad0a")
    proof = json.loads(PROOF.read_bytes())
    backend = json.loads(BACKEND.read_bytes())
    for report in (proof, backend):
        for file, expected in report["input_sha256"].items():
            check_hash(ROOT / file, expected)
    staged = joined.stage(work / "staged")
    for name, expected in proof["staged_sha256"].items():
        check_hash(staged.with_name(name), expected)

    lookup = ["-L", f"dependency={verus.parent}", "-L", f"dependency={work}"]
    def library(name, source, *extra):
        capture([rustc, "--edition=2021", "--crate-name", name, "--crate-type", "rlib",
                 "--out-dir", work, *lookup, "--extern", f"vstd={verus.parent}/libvstd.rlib", *extra, source], work)
        return ["--extern", f"{name}={work}/lib{name}.rlib"]

    boundary = library("confined_boundary", joined.conversation.service.BOUNDARY / "lib.rs")
    dummy = library("length_dummy", HERE / "length_dummy.rs", *boundary)
    scheduler = library("application_scheduler", staged, *boundary)
    values = reference()
    constants = []
    for name, data in values.items():
        if name.endswith("_KEY"):
            constants.append(f"pub const {name}: [u8; 32] = {list(data)};")
        else:
            data_type = "&[u8; 8]" if name == "ID" else "&[u8]"
            constants.append(f"pub const {name}: {data_type} = &{list(data)};")
    (work / "reference.rs").write_text("\n".join(constants) + "\n")
    for name in ["protected_snow.rs", "snow_traffic.rs"]:
        shutil.copyfile(HERE / name, work / name)
    (work / "Cargo.toml").write_text(f"""
[package]
name = "protected-snow-fixture"
version = "0.1.0"
edition = "2021"
[[bin]]
name = "protected-snow"
path = "protected_snow.rs"
[dependencies]
curve25519-dalek = {{ version = "=4.1.3", default-features = false }}
sha2 = "=0.10.9"
snow = {{ path = {json.dumps(str(snow.SNOW))}, default-features = false, features = ["default-resolver", "use-chacha20poly1305", "use-curve25519", "use-sha2", "use-getrandom"] }}
""")
    shutil.copyfile(snow.LOCK, work / "Cargo.lock")
    capture([cargo, "metadata", "--offline", "--format-version=1"], work)
    selected = snow.dependencies(work / "Cargo.lock")
    if not selected or not selected <= snow.dependencies(snow.LOCK):
        raise ValueError("fixture dependencies differ from the application lockfile")
    target = work / "target"
    capture([cargo, "rustc", "--bin", "protected-snow", "--locked", "--offline", "--release",
             "--target-dir", target, "--", *lookup, *boundary, *dummy, *scheduler], work)
    _, output = capture([target / "release/protected-snow"], work)
    if output.splitlines() != CASES:
        raise ValueError(f"incomplete protected conversation replay: {output}")
    sources = [Path(__file__), HERE / "protected_snow.rs", HERE / "snow_traffic.rs",
               HERE / "check_snow_traffic.py", HERE / "check_protected_receipt_work.py", PROOF, BACKEND, snow.LOCK]
    return {
        "input_sha256": {str(p.relative_to(ROOT)): sha(p) for p in sources},
        "reference_frame_sha256": {k: snow.digest(v).hex() for k, v in values.items()
                                   if k in {"FIRST", "SECOND", "REQUEST", "COMPLETE", "CANCELLED",
                                            "COMPLETE_RECEIPT", "CANCEL_RECEIPT", "OTHER_ID"}},
        "checked_schedules": CASES,
        "registered_package_count": len(selected),
        "verified_source_items_in_referenced_proof": proof["verified_joined_items"],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--cargo", default="cargo")
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory() as directory:
        result = check(Path(directory), args.verus.resolve(), args.rustc, args.cargo)
    print(json.dumps(result, indent=2, sort_keys=True))
