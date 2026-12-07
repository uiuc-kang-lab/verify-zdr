"""Collect or verify signed user instruction counter availability on a public diagnostic guest."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import time

from check_recipient_pair import epoch
from recipient_pair_host import connect

PROBE = "7a6162ffc5b573b178dcefad985d5765d6d4dd510c8c00865aff557308117dda"
REPORT_BYTES = 17 * 8


def collect(cid, directory):
    directory.mkdir()
    challenge = os.urandom(32)
    with connect(cid, 5121, time.monotonic() + 60) as stream:
        stream.settimeout(45)
        stream.sendall(challenge)
        stream.shutdown(1)
        data = bytearray()
        while True:
            chunk = stream.recv(8192)
            if not chunk:
                break
            data.extend(chunk)
            if len(data) > REPORT_BYTES + 4 + 16384:
                raise ValueError("oversized diagnostic reply")
    observed = int(time.time())
    if len(data) < REPORT_BYTES + 5 or int.from_bytes(data[REPORT_BYTES:REPORT_BYTES+4], "big") != len(data)-REPORT_BYTES-4:
        raise ValueError("incomplete diagnostic reply")
    (directory / "reply.bin").write_bytes(data)
    (directory / "capture.json").write_text(json.dumps(dict(cid=cid, challenge=challenge.hex(),
                                                             observed_at=observed), indent=2) + "\n")


def verify(directory, enrollment, launch, verifier):
    image = json.loads(enrollment.read_bytes())
    pinned = Path(__file__).with_name("guest-counter-fixture") / "guest-image.json"
    if image != json.loads(pinned.read_bytes()):
        raise ValueError("different project-enrolled diagnostic image")
    guest = json.loads(launch.read_bytes())
    cap = json.loads((directory / "capture.json").read_bytes())
    if (image["components"][image["entry"]]["sha256"] != PROBE or
            sha256(verifier.read_bytes()).hexdigest() != PROBE or
            guest["Flags"] != "NONE" or guest["State"] != "RUNNING" or guest["EnclaveCID"] != cap["cid"] or
            any(guest["Measurements"].get(k) != v for k, v in image["pcrs"].items())):
        raise ValueError("different diagnostic executable, launch or measurements")
    result = json.loads(subprocess.check_output(
        [verifier, *[image["pcrs"][f"PCR{i}"] for i in range(3)], cap["challenge"], str(cap["observed_at"])],
        input=(directory / "reply.bin").read_bytes()))
    if epoch(result["signed_module"]) != epoch(guest["EnclaveID"]):
        raise ValueError("signed diagnostic from another enclave")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="action", required=True)
    cap = modes.add_parser("collect")
    cap.add_argument("cid", type=int)
    cap.add_argument("directory", type=Path)
    check = modes.add_parser("verify")
    for name in ("directory", "enrollment", "launch", "verifier"):
        check.add_argument(name, type=Path)
    args = parser.parse_args()
    if args.action == "collect":
        collect(args.cid, args.directory)
    else:
        print(json.dumps(verify(args.directory, args.enrollment, args.launch, args.verifier), indent=2))
