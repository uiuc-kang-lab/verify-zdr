"""Collect the guest's fresh attestation over an addressed VSOCK connection."""
import argparse
import json
import os
from pathlib import Path
import socket
import subprocess
import time


def nitro(*args):
    return json.loads(subprocess.check_output(["nitro-cli", *args], text=True))


def capture(image, directory):
    directory.mkdir()
    before = nitro("describe-enclaves")
    launch = nitro("run-enclave", "--cpu-count", "2", "--memory", "1024", "--eif-path", str(image))
    identity = launch["EnclaveID"]
    try:
        state, = [entry for entry in nitro("describe-enclaves") if entry["EnclaveID"] == identity]
        if state["Flags"] != "NONE" or state["State"] != "RUNNING":
            raise ValueError("unexpected launch state")
        nonce = os.urandom(32)
        deadline = time.monotonic()+45
        while True:
            with socket.socket(socket.AF_VSOCK, socket.SOCK_STREAM) as peer:
                peer.settimeout(10)
                try:
                    peer.connect((launch["EnclaveCID"], 5108))
                except OSError:
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.25)
                    continue
                peer.sendall(nonce)
                response = bytearray()
                while len(response) <= 12288:
                    chunk = peer.recv(12289-len(response))
                    if not chunk:
                        break
                    response.extend(chunk)
                if not 1 <= len(response) <= 12288:
                    raise ValueError("invalid NSM response extent")
                break
        (directory/"response.cbor").write_bytes(response)
        record = {"launch": state, "nonce": nonce.hex()}
    finally:
        if any(entry["EnclaveID"] == identity for entry in nitro("describe-enclaves")):
            nitro("terminate-enclave", "--enclave-id", identity)
    record["other_launches_before"] = [entry["EnclaveID"] for entry in before]
    record["launches_after"] = [entry["EnclaveID"] for entry in nitro("describe-enclaves")]
    (directory/"capture.json").write_text(json.dumps(record, indent=2)+"\n")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("image", type=Path)
    cli.add_argument("directory", type=Path)
    args = cli.parse_args()
    capture(args.image, args.directory)
