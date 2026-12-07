"""Hold one authorized native V2 route through observer-endorsed retirement."""
import argparse
import json
import math
import os
from pathlib import Path
import platform
import re
import select
import subprocess
import sys

import custody

ENROLLMENT = {
    "address", "launch_id", "port", "relay_pid", "relay_start_ticks", "enclave_cid",
    "expected_operator_spki", "expected_observer_spki",
}
FILE_ROLES = {"client", "policy", "operator_key", "observer_key", "installation_signature", "launch", "before", "running"}
INVENTORIES = {"before", "launch", "running"}
CAPTURE_ERRORS = (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError, custody.QUALIFY["ScheduleStopped"])
COMMAND_ERRORS = (*CAPTURE_ERRORS, EOFError)


def load_request(path):
    raw = custody.BASE["read_bounded"](path, 65_536)
    request = json.loads(raw, object_pairs_hook=custody.STOP["object_fields"])
    if type(request) is not dict or request.keys() != {"enrollment", "files", "sha256"}:
        raise ValueError("expected a protected custody request")
    enrollment, files, pins = (request[role] for role in ("enrollment", "files", "sha256"))
    if (type(enrollment) is not dict or enrollment.keys() != ENROLLMENT
            or type(files) is not dict or files.keys() != FILE_ROLES
            or type(pins) is not dict or pins.keys() != INVENTORIES):
        raise ValueError("expected the original installation and inventory roles")
    if any(type(name) is not str or not name or "\0" in name for name in files.values()):
        raise ValueError("expected a protected source path for each custody role")
    if any(type(pin) is not str or re.fullmatch("[0-9a-f]{64}", pin) is None for pin in pins.values()):
        raise ValueError("expected original SHA-256 digests for before, launch and running")
    paths = {role: path.parent / name for role, name in files.items()}
    readiness = {name: paths.pop(name) for name in ("before", "running")}
    return ({**enrollment, **paths, "expected_launch_sha256": pins["launch"]},
            {**readiness, "expected_before_sha256": pins["before"], "expected_running_sha256": pins["running"]})


def wait_for_relay_exit(pidfd):
    poller = select.poll()
    poller.register(pidfd, select.POLLIN)
    if not any(flags & select.POLLIN and not flags & select.POLLNVAL for _, flags in poller.poll()):
        raise ValueError("could not observe the original relay pidfd exit")


def operator_handoff(stage, output):
    if stage == "readiness_signature_missing":
        print("The detached readiness.sig is missing. Supply it before retrying admission.", file=sys.stderr)
        return
    instructions = {
        "readiness_signature": f"Have the independent observer sign readiness.json as readiness.sig in {output}.",
        "capture_finished": "Capture has ended. Coordinate the original relay and enclave shutdown.",
        "retirement_inventory": f"The original relay exited. Supply the trusted post-exit retirement-inventory.json in {output}.",
        "retirement_signature": f"Have the independent observer sign retirement.json as retirement.sig in {output}.",
    }
    print(instructions[stage], file=sys.stderr)
    print("Press Enter when this stage is ready.", file=sys.stderr)
    if not sys.stdin.readline():
        raise EOFError("operator handoff ended while holding the original lease")


def operate(request, directory, output, *, relay_pidfd, timeout=240, prompt_input_fd=None,
            stop_on_complete_response=False, handoff=operator_handoff):
    """Use the existing one-use controller and keep its held route across handoffs."""
    if not math.isfinite(timeout) or timeout <= 0:
        raise ValueError("capture timeout must be positive and finite")
    if type(relay_pidfd) is not int or relay_pidfd < 3:
        raise ValueError("supply the original relay pidfd on a separate inherited descriptor")
    if prompt_input_fd is not None and (type(prompt_input_fd) is not int or prompt_input_fd < 3
                                       or prompt_input_fd == relay_pidfd):
        raise ValueError("the protected prompt requires a separate inherited descriptor")
    if type(stop_on_complete_response) is not bool:
        raise ValueError("complete response stop control must be Boolean")
    installation, ready_inputs = load_request(request)
    write = custody.QUALIFY["OLD"]["write_protected"]
    pidfd = os.dup(relay_pidfd)
    try:
        output.mkdir(mode=0o700)
        with custody.reserve(directory, relay_pidfd=pidfd, **installation) as lease:
            write(output / "launch-claim.json", lease.claim_bytes)
            statement = output / "readiness.json"
            write(statement, lease.readiness_statement(**ready_inputs))
            evidence = custody.ReadinessEvidence(**ready_inputs, statement=statement,
                                                 observer_signature=output / "readiness.sig")
            capture_failure = None
            while True:
                handoff("readiness_signature", output)
                try:
                    lease.capture(output=output / "session", journal=output / "serial-capture.json",
                                  timeout=timeout, prompt_input_fd=prompt_input_fd, readiness=evidence,
                                  stop_on_complete_response=stop_on_complete_response)
                except CAPTURE_ERRORS as error:
                    if not lease.capture_attempted:
                        if (isinstance(error, FileNotFoundError)
                                and error.filename == os.fspath(evidence.observer_signature)
                                and output.is_dir()):
                            handoff("readiness_signature_missing", output)
                            continue
                        raise
                    capture_failure = error
                break

            handoff("capture_finished", output)
            wait_for_relay_exit(pidfd)
            inventory = output / "retirement-inventory.json"
            handoff("retirement_inventory", output)
            write(output / "retirement.json", lease.retirement_statement(inventory))
            handoff("retirement_signature", output)
            receipt = lease.retire(inventory, output / "retirement.sig")
            write(output / "retirement-receipt.json", receipt)
            if capture_failure is not None:
                raise capture_failure
    finally:
        os.close(pidfd)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path, help="protected operator request")
    parser.add_argument("directory", type=Path, help="existing owner-only durable controller directory")
    parser.add_argument("output", type=Path, help="new private directory for this capture and handoffs")
    parser.add_argument("--relay-pidfd", required=True, type=int, help="inherited original approved relay pidfd")
    parser.add_argument("--prompt-input-fd", type=int, help="inherited protected prompt input")
    parser.add_argument("--timeout", type=float, default=240)
    parser.add_argument("--stop-on-complete-response", action="store_true")
    try:
        args = parser.parse_args()
        if sys.platform != "linux" or platform.machine() != "x86_64":
            raise ValueError("operator custody capture requires native Linux x86-64")
        operate(**vars(args))
    except COMMAND_ERRORS as error:
        parser.exit(1, str(error) + "\n")
