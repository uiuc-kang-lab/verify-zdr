#!/usr/bin/env python3
"""Replay the application lane and require each corruption to fail its own postcondition."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

from check_executable_observer import capture, sha, strict
from check_traffic_backend import BASES, stage_traffic_backend

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OFFER = ROOT / "tee/boundary/src/offer.rs"
FRAME = HERE / "application_frame.rs"
LANE = HERE / "application_lane.rs"
FRAME_RECORD = HERE / "application_frame_evidence.json"
TRAFFIC_RECORD = HERE / "traffic_backend_evidence.json"
NATIVE = ROOT / "proof/model-decoder"
RECEIPT = NATIVE / "application-receipt-evidence.json"
RESPONSE = NATIVE / "response-frame-evidence.json"

CONTROLS = {
    "hash_receipt_instead_of_sent_ciphertext":
        ("received", "let d = H::digest(ciphertext);", "let d = H::digest(&body);"),
    "invert_receipt_attempt":
        ("receipt_decision", "if attempted {\n            let mut body", "if !attempted {\n            let mut body"),
    "deliver_response_to_request_port":
        ("received", "Phase::Response => In::ReceiveResponse(body),", "Phase::Response => In::ReceiveRequest(body),"),
    "drop_original_response_flag":
        ("seal", "In::Response(plaintext,use_original)),", "In::Response(plaintext,false)),"),
    "invert_flush_success":
        ("flush", "self.state = if !success { State::Closed }", "self.state = if success { State::Closed }"),
}


def check_hash(path, expected):
    if sha(path) != expected:
        raise ValueError(f"different proof input: {path}")


def record_images():
    """Align the independent source and service ELF certificates by exact identity."""
    receipt = json.loads(RECEIPT.read_bytes())
    response = json.loads(RESPONSE.read_bytes())
    predecessor = receipt["predecessor"]
    check_hash(ROOT / predecessor["path"], predecessor["sha256"])
    images = {name: image["elf_sha256"] for name, image in response["images"].items()}
    if set(images) != {"original", "framed"} or images != predecessor["images"]:
        raise ValueError("the native receipt and frame certificates select different service binaries")
    for name in ("proof/model-decoder/application_receipt.rs", "tee/producer/src/client_receipt.rs", "tee/boundary/src/effects.rs"):
        check_hash(ROOT / name, receipt["proof_inputs_sha256"][name])
    for name in ("proof/model-decoder/check_response_frame.py", "tee/boundary/src/effects.rs"):
        check_hash(ROOT / name, response["source_inputs_sha256"][name])
    return images


def stage(work):
    folder = work / "proof/noise-packets"
    stage_traffic_backend(folder)
    backend = json.loads(TRAFFIC_RECORD.read_bytes())["staged_sha256"]
    for module in BASES:
        path = folder / (module + ".rs")
        check_hash(path, backend[path.name])
    frame_inputs = json.loads(FRAME_RECORD.read_bytes())["source_sha256"]
    for path in (FRAME, OFFER):
        check_hash(path, frame_inputs[str(path.relative_to(ROOT))])
    codec = work / OFFER.relative_to(ROOT)
    codec.parent.mkdir(parents=True)
    shutil.copyfile(OFFER, codec)
    shutil.copyfile(FRAME, folder / FRAME.name)
    shutil.copyfile(LANE, folder / LANE.name)
    crate = folder / "lib.rs"
    crate.write_text("pub mod flight_sessions;\npub mod application_frame;\npub mod application_lane;\n")
    return crate


def reject(work, flags, crate, baseline):
    target = crate.with_name(LANE.name)
    source = target.read_text()
    results = {}
    for name, (method, original, changed) in CONTROLS.items():
        if source.count(original) != 1:
            raise ValueError(f"ambiguous mutation site for {name}")
        target.write_text(source.replace(original, changed))
        try:
            status, log = capture([*flags, crate], work, ok=False)
        finally:
            target.write_text(source)
        starts = list(re.finditer(r"^    pub fn (\w+)", source, re.M))
        begin = next(p.start() for p in starts if p[1] == method)
        end = next((p.start() for p in starts if p.start() > begin), len(source))
        lo, hi = (source.count("\n", 0, p) + 1 for p in (begin, end))
        errors = re.findall(r"^error: postcondition not satisfied\n\s*--> [^\n]*application_lane\.rs:(\d+):\d+", log, re.M)
        if (not status or not errors or any(not lo <= int(line) < hi for line in errors)
                or not re.search(rf"^verification results:: {baseline - 1} verified, 1 errors?$", log, re.M)
                or re.search(r"rlimit|timeout|timed out|resource limit|partial verification|error\[E", log, re.I)):
            raise ValueError(f"{name} failed to reject {method}'s postcondition\n{log}")
        results[name] = {"method": method, "diagnostic": "postcondition not satisfied"}
    return results


def run(work, verus):
    images = record_images()
    crate = stage(work)
    flags = [verus, "--crate-name", "application_lane_check", "--crate-type", "lib", "--no-cheating",
             "--triggers-mode", "silent", "--num-threads", "2", "--out-dir", work]
    count = strict([*flags, crate], work)
    if count != 142:
        raise ValueError(f"unexpected strict proof count {count}")
    bound = re.search(
        r"pub proof fn storage_bound\(&self\)\s+requires self.valid\(\),\s+"
        r"ensures self.stored_bytes\(\) <= if self.side\(\) == Side::Client "
        r"\{ (\d+)int \} else \{ (\d+)int \}",
        crate.with_name(LANE.name).read_text(),
    )
    if not bound:
        raise ValueError("expected a verified per-side storage bound")
    inputs = (Path(__file__), LANE, FRAME, OFFER, HERE / "check_traffic_backend.py",
              HERE / "check_executable_observer.py", TRAFFIC_RECORD, FRAME_RECORD, RECEIPT, RESPONSE)
    return {"verified_including_dependencies": count, "semantic_controls": reject(work, flags, crate, count),
            "retained_packet_byte_bounds": {"client": int(bound[1]), "server": int(bound[2])},
            "referenced_service_elf_sha256": images,
            "input_sha256": {str(p.resolve().relative_to(ROOT)): sha(p) for p in inputs},
            "tools_sha256": {n: sha(verus.parent / n) for n in ("verus", "rust_verify", "vstd.vir", "z3")}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or supply --verus")
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(run(Path(tmp), args.verus.resolve()), indent=2, sort_keys=True))
