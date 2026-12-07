"""Run the retained client through the native relay to one running development enclave."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
sys.path.insert(0, str(PROOF / "padded-client-successor"))
import dev_session as dev


def wait_for_listener(child, address, deadline):
    """The singleton listener accepts only once. Inspect its inode without connecting."""
    proc = Path("/proc") / str(child.pid)
    local = dev.observer._tcp_address(address)
    while child.poll() is None:
        rows = [line.split() for line in (proc / "net/tcp").read_text().splitlines()[1:]]
        owners = {"socket:[" + row[9] + "]" for row in rows if row[1] == local and row[3] == "0A"}
        for fd in (proc / "fd").iterdir():
            try:
                if os.readlink(fd) in owners:
                    return
            except FileNotFoundError:
                continue
        time.sleep(min(.02, dev.observer._remaining(deadline)))
    raise ValueError("native relay exited before listening")


def run(args):
    evidence = PROOF / "padded-successor-nitro/evidence.json"
    image = json.loads(evidence.read_bytes())["image"]
    policy = dev.client_policy(evidence, PROOF / "padded-successor-eif/deployment.json")
    if policy != (PROOF / "padded-successor-nitro/policy.json").read_bytes():
        raise ValueError("measured development policy differs")
    client = args.client.read_bytes()
    dev.check_client(client)
    relay = args.relay.read_bytes()
    if hashlib.sha256(relay).hexdigest() != args.expected_relay_sha256:
        raise ValueError("native relay differs from expected ELF")
    enclaves = json.loads(subprocess.check_output(["nitro-cli", "describe-enclaves"]))
    match = [e for e in enclaves if e["EnclaveCID"] == args.cid and e["State"] == "RUNNING"]
    if len(match) != 1 or match[0]["Flags"] != "NONE":
        raise ValueError("expected a running non-debug enclave")
    case = dev.observer.PUBLIC_CASE
    deadline = time.monotonic() + 300
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for name, data in (("client", client), ("relay", relay)):
            (folder / name).write_bytes(data)
            (folder / name).chmod(0o500)
        (folder / "policy.json").write_bytes(policy)
        with socket.socket() as reserve:
            reserve.bind(("127.0.0.1", 0))
            address = reserve.getsockname()
        endpoint = f"{address[0]}:{address[1]}"
        forwarder = subprocess.Popen([folder / "relay", endpoint, str(args.cid)], stdin=subprocess.DEVNULL)
        try:
            wait_for_listener(forwarder, address, deadline)
            result = subprocess.run([folder / "client", folder / "policy.json", endpoint, str(case["token_limit"])],
                                    input=case["prompt"].encode("ascii"), capture_output=True,
                                    timeout=dev.observer._remaining(deadline), check=True)
            if result.stdout != case["completed_response"].encode("ascii"):
                raise ValueError("client output differs from public reference")
            status = forwarder.wait(timeout=dev.observer._remaining(deadline))
            if status != 0:
                raise ValueError(f"native relay exited with status {status}")
        finally:
            if forwarder.poll() is None:
                forwarder.kill()
                forwarder.wait()
    return {"image": image, "policy_sha256": hashlib.sha256(policy).hexdigest(), "client_sha256": dev.ELF_SHA,
            "relay_sha256": args.expected_relay_sha256, "public_case": dict(case), "client_exit": result.returncode,
            "relay_exit": status, "client_stdout": result.stdout.decode("ascii"),
            "enclave_cid": args.cid, "flags": match[0]["Flags"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cid", type=int)
    parser.add_argument("client", type=Path)
    parser.add_argument("relay", type=Path)
    parser.add_argument("expected_relay_sha256")
    print(json.dumps(run(parser.parse_args()), indent=2))
