"""Replay just the public response headers and relay chunk boundaries of two archived runs."""
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
RECORDS = HERE.parent / "model-decoder"
VECTOR = HERE / "committed_header_public_replay.rs"
ARCHIVES = (
    (RECORDS / "interleaved_peers_evidence.json", "honest",
     "bd3bcfa58498555e42142486cb7e2497e43fd9e7c13046f4009e5b6bfaeccbe6"),
    (RECORDS / "interleaved_model_answers_evidence.json", "model-answer",
     "8681cd7165d7f676b5b0b23dc91c13410ae1fc7589c1d33ef8c89ade32b8c5bf"),
)


def inputs():
    return (Path(__file__).resolve(), VECTOR, *(path for path, _, _ in ARCHIVES))


def public_transfer(relay, service):
    (read,) = [e for e in relay if e.get("phase") == "response" and e.get("read") == service]
    (delivery,) = [e for e in relay if e.get("phase") == "response"
                   and e.get("from") == service and e.get("deliver_to") == service]
    frame = bytes.fromhex(read["frame"])
    header = frame[:4]
    size = int.from_bytes(header, "big")
    sizes = delivery["write_sizes"]
    if len(header) != 4 or not 26 <= size <= 61466 or len(frame) != 4 + size:
        raise ValueError("archived public response framing changed")
    if any(type(n) is not int or n <= 0 for n in sizes) or sum(sizes) != len(frame):
        raise ValueError("relay byte counts fail to account for its complete frame")
    # A relay write can span the public header and ciphertext. Pass only its header part.
    remaining = 4
    cuts = []
    for n in sizes:
        amount = min(n, remaining)
        cuts.append(amount)
        remaining -= amount
        if remaining == 0:
            break
    return header.hex(), cuts


def run(work, verus, rustc, rlib):
    profiles = {"original": [], "framed": []}
    for path, schedule, digest in ARCHIVES:
        raw = path.read_bytes()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(f"archived fixture changed: {path.name}")
        relay = json.loads(raw)["schedules"]["max"][schedule]["relay"]
        for service in profiles:
            profiles[service].append(public_transfer(relay, service))
    # Calibration uses only the original service. The checker receives the framed
    # runs as separate inputs after the public table has been fixed.
    lines = [f"fit {header}" for header, _ in profiles["original"]]
    lines += [f"check {header} " + " ".join(map(str, cuts)) for header, cuts in profiles["framed"]]
    binary = Path(work) / "committed-public-archive"
    subprocess.run([rustc, "--edition=2021", "-C", "opt-level=2", "-L", f"dependency={verus.parent}",
                    "--extern", f"committed_header_writes={rlib}", VECTOR, "-o", binary], check=True)
    result = subprocess.run([binary], input="\n".join(lines) + "\n", text=True,
                            capture_output=True, check=True).stdout.splitlines()
    if result != ["zero-byte-prefix commitments 0000001a 0000001a",
                  "matched 2/2 first relay header pieces and 1/2 completed headers"]:
        raise ValueError(f"unexpected held-out replay: {result}")
    return {"calibration_service": "original", "held_out_service": "framed",
            "public_transfer_projection": profiles, "verified_output": result}
