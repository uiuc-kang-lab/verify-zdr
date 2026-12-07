"""Sample protected readiness before the authorized serial V2 forwarding route."""
import argparse
import json
import os
from pathlib import Path
import runpy
import socket
import stat
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
CUSTODY = runpy.run_path(str(PROOF / "padded-native-serial-launch-custody/custody.py"))
Q, BASE, GATE, STOP = (CUSTODY[name] for name in ("QUALIFY", "BASE", "GATE", "STOP"))
TCP = runpy.run_path(str(PROOF / "padded-native-upstream-relay-custody/guard.py"))
PURPOSE = "fv-zdr/native-x86-padded-v2-serial-launch-readiness/v1"
INPUTS = ("before", "launch", "running")
LIMIT = 65536
MAX_EXECUTABLE_BYTES = TCP["MAX_EXECUTABLE_BYTES"]


def ready_inventory(before, launch, running, installed):
    relay = installed["relay"]
    launch_id = installed["enrollment"]["launch_id"]
    CUSTODY["launch_key"](launch_id)
    if before != [] or type(running) is not list or len(running) != 1:
        raise ValueError("expected an empty prior inventory and one live selected enclave")
    if (type(launch) is not dict or launch.get("EnclaveID") != launch_id
            or type(launch.get("EnclaveCID")) is not int or launch["EnclaveCID"] != relay["enclave_cid"]
            or not STOP["uint64"](launch.get("ProcessID")) or not launch["ProcessID"]):
        raise ValueError("different original Nitro launch identity or CID")
    live = running[0]
    if (type(live) is not dict or any(key not in live or live[key] != value for key, value in launch.items())
            or live.get("Flags") != "NONE" or live.get("State") != "RUNNING"):
        raise ValueError("the trusted inventory has no matching running non-debug launch")
    pcrs = installed["selected_fixed_profile"]["pcrs"]
    observed = live.get("Measurements")
    if type(observed) is not dict or any(observed.get(pcr) != pin for pcr, pin in pcrs.items()):
        raise ValueError("live measurements differ from the operator-approved policy")
    return pcrs


def owned_listener(relay, port):
    expected = TCP["tcp_address"](("127.0.0.1", port))
    fd = os.open("net/tcp", os.O_RDONLY | os.O_CLOEXEC, dir_fd=relay.proc)
    with os.fdopen(fd, encoding="ascii") as net:
        rows = [fields for line in net if len(fields := line.split()) > 9 and fields[1] == expected]
    if len(rows) != 1 or rows[0][2:4] != ["00000000:0000", "0A"]:
        raise ValueError("the authorized loopback endpoint lacks a unique idle listener")
    inode = int(rows[0][9])
    sockets = relay.sockets()
    fds = sorted(fd for fd, owner in sockets.items() if inode > 0 and owner == inode)
    if len(fds) != 1:
        raise ValueError("the original relay does not own exactly one listening descriptor")
    return {"port": port, "inode": inode, "fd": fds[0]}


def sample_listener(*, pid, pidfd, start_ticks, expected_sha256, port):
    before = time.monotonic_ns()
    with CUSTODY["DESCRIPTORS"](pid, pidfd) as relay:
        if CUSTODY["start_ticks"](relay) != start_ticks:
            raise ValueError("the original held relay start tick differs")
        fd = os.open("exe", os.O_RDONLY | os.O_CLOEXEC, dir_fd=relay.proc)
        with os.fdopen(fd, "rb") as image:
            info = os.fstat(image.fileno())
            if (not stat.S_ISREG(info.st_mode) or not 0 < info.st_size <= MAX_EXECUTABLE_BYTES
                    or BASE["sha"](image.read(info.st_size + 1)) != expected_sha256):
                raise ValueError("the live relay executable differs from the pinned profile")
            saved = TCP["executable_state"](info)
            listener = owned_listener(relay, port)
            if (saved != TCP["executable_state"](os.fstat(image.fileno()))
                    or saved != TCP["executable_state"](os.stat("exe", dir_fd=relay.proc))
                    or CUSTODY["start_ticks"](relay) != start_ticks or owned_listener(relay, port) != listener):
                raise ValueError("the original relay listener changed during readiness sampling")
            relay.live()
    return {"pid": pid, "start_ticks": start_ticks, "executable_sha256": expected_sha256,
            "listener": listener, "monotonic_bracket_ns": [before, time.monotonic_ns()]}


def setup(work, *, before, launch, running, expected_before_sha256, expected_launch_sha256,
          expected_running_sha256, installation_signature, **inputs):
    installed = Q["installation_statement"](work, **inputs)
    relay = installed["relay"]
    if "enclave_cid" not in relay:
        raise ValueError("readiness requires the original signed VSOCK installation")
    payload = GATE.canonical(installed)
    operator_signature = Q["signed_snapshot"](work, "installation.json", payload,
                                             installation_signature, work / "operator.pub")
    paths = (before, launch, running)
    pins = (expected_before_sha256, expected_launch_sha256, expected_running_sha256)
    records = []
    for name, path, pin in zip(INPUTS, paths, pins, strict=True):
        raw = BASE["read_bounded"](path, LIMIT)
        if BASE["sha"](raw) != pin:
            raise ValueError(f"original {name} record differs from its independent SHA-256")
        records.append(json.loads(raw, object_pairs_hook=STOP["object_fields"]))
    measurements = ready_inventory(*records, installed)
    return {
        "purpose": PURPOSE,
        "source_sha256": BASE["sha"](Path(__file__).read_bytes()),
        "installation_sha256": BASE["sha"](payload), "installation_signature_sha256": operator_signature,
        "native_record_sha256": dict(zip(INPUTS, pins, strict=True)),
        "enrollment": installed["enrollment"], "relay": relay,
        "measurements": measurements, "observer_spki_der_sha256": installed["observer_spki_der_sha256"],
    }


def prepare(*, relay_pidfd, **inputs):
    """Build the observer's statement around a live relay without connecting."""
    with tempfile.TemporaryDirectory(prefix="v2-serial-readiness-") as temporary:
        statement = setup(Path(temporary), **inputs)
        relay = statement["relay"]
        sample = sample_listener(pid=relay["pid"], pidfd=relay_pidfd, start_ticks=relay["start_ticks"],
                                 expected_sha256=relay["executable_sha256"], port=relay["port"])
        return GATE.canonical(dict(statement, listener_sample=sample))


def validate_sample(sample, expected):
    if (type(sample) is not dict or sample.keys() !=
            {"pid", "start_ticks", "executable_sha256", "listener", "monotonic_bracket_ns"}
            or any(type(sample[key]) is not type(expected[key]) or sample[key] != expected[key]
                   for key in ("pid", "start_ticks", "executable_sha256"))):
        raise ValueError("the signed sample belongs to a different relay lifetime or executable")
    listener, bracket = sample["listener"], sample["monotonic_bracket_ns"]
    if (type(listener) is not dict or listener.keys() != {"port", "inode", "fd"}
            or not all(map(STOP["uint64"], listener.values())) or listener["port"] != expected["port"]
            or not listener["inode"] or type(bracket) is not list or len(bracket) != 2
            or not all(map(STOP["uint64"], bracket)) or bracket[0] > bracket[1]):
        raise ValueError("invalid protected listener sample")


def bind_lease(claim, expected_pin, readiness):
    raw = BASE["read_bounded"](claim, LIMIT)
    if BASE["sha"](raw) != expected_pin:
        raise ValueError("the local lease differs from its independently selected digest")
    record = json.loads(raw, object_pairs_hook=STOP["object_fields"])
    fields = ("installation_sha256", "installation_signature_sha256", "enrollment", "relay", "observer_spki_der_sha256")
    expected = {name: readiness[name] for name in fields}
    expected.update(purpose=CUSTODY["CLAIM_PURPOSE"], launch_sha256=readiness["native_record_sha256"]["launch"])
    if record != expected:
        raise ValueError("the local lease does not bind this approved readiness")
    return expected_pin


def verify(*, statement, observer_signature, lease_claim=None, expected_lease_sha256=None, **inputs):
    """Authenticate the protected ready sample and optionally bind the durable claim."""
    if (lease_claim is None) != (expected_lease_sha256 is None):
        raise ValueError("lease linkage requires the exact claim and its independent digest")
    with tempfile.TemporaryDirectory(prefix="v2-serial-readiness-review-") as temporary:
        work = Path(temporary)
        expected = setup(work, **inputs)
        raw = BASE["read_bounded"](statement, LIMIT)
        signed = json.loads(raw, object_pairs_hook=STOP["object_fields"])
        if (type(signed) is not dict or signed.keys() != expected.keys() | {"listener_sample"}
                or any(signed[key] != value for key, value in expected.items())):
            raise ValueError("the observer statement differs from the original launch evidence")
        validate_sample(signed["listener_sample"], expected["relay"])
        observer = Q["signed_snapshot"](work, "readiness.json", raw, observer_signature, work / "observer.pub")
        claim = None if lease_claim is None else bind_lease(lease_claim, expected_lease_sha256, signed)
        return GATE.canonical({
            "operation": "verified_protected_launch_readiness",
            "statement_sha256": BASE["sha"](raw), "observer_signature_sha256": observer,
            "lease_claim_sha256": claim, "statement": signed,
        })


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for action in ("prepare", "verify"):
        command = commands.add_parser(action)
        for name in ("client", "policy", "operator-key", "observer-key", "installation-signature",
                     "before", "launch", "running", "output"):
            command.add_argument("--" + name, required=True, type=Path)
        for name in ("expected-operator-spki", "expected-observer-spki", "launch-id",
                     "expected-before-sha256", "expected-launch-sha256", "expected-running-sha256"):
            command.add_argument("--" + name, required=True)
        for name in ("address", "port", "relay-pid", "relay-start-ticks", "enclave-cid"):
            command.add_argument("--" + name, required=True, type=int)
        if action == "prepare":
            command.add_argument("--relay-pidfd", required=True, type=int)
        else:
            command.add_argument("--statement", required=True, type=Path)
            command.add_argument("--observer-signature", required=True, type=Path)
            command.add_argument("--lease-claim", type=Path)
            command.add_argument("--expected-lease-sha256")
    arguments = vars(parser.parse_args())
    command = arguments.pop("command")
    output = arguments.pop("output")
    try:
        Q["OLD"]["write_protected"](output, (prepare if command == "prepare" else verify)(**arguments))
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        parser.exit(1, str(error) + "\n")
