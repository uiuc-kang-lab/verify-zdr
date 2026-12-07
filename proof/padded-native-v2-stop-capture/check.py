"""Replay censored notice cuts and use the original ingress and writer."""
from contextlib import contextmanager
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import socket
import sys
import time
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
ARCHIVE = PROOF / "padded-x86-nitro/native-client-session"
QUALIFIED = ARCHIVE.with_name("native-client-session-evidence.json")
sys.path[:0] = [str(PROOF / name) for name in ("padded-native-v2-live-events",
                "padded-native-v2-event-ingress", "padded-successor-nitro")]
import collector
import ingress
import replay_returns
from record import Log, Recorder
import verify

ADDRESS = 8
LAUNCH = "fixture-original-enrollment"


@contextmanager
def pipes():
    reader, prompt, completion = ingress.open_session(ADDRESS)
    try:
        yield reader, (prompt, completion)
    finally:
        reader.stop()
        os.close(prompt)
        os.close(completion)


def check(actual, expected):
    if actual != expected:
        raise ValueError(f"different stopped status: {actual!r}")


def validate(raw, protected, challenge):
    return verify.verify(raw, json.dumps(protected).encode(), address=ADDRESS, challenge=challenge, launch_id=LAUNCH)


def reject(raw, protected, challenge, reason):
    try:
        validate(raw, protected, challenge)
    except ValueError as error:
        check(str(error), reason)
    else:
        raise ValueError("negative control accepted")


def archived():
    run = json.loads(QUALIFIED.read_bytes())["runs"][0]
    for name in ("public-frames.bin", "socket-returns.json"):
        check(verify.sha((ARCHIVE / name).read_bytes()), run["archive_sha256"][name])
    data = (ARCHIVE / "public-frames.bin").read_bytes()
    frames = replay_returns.frames(data)
    raw = json.loads((ARCHIVE / "socket-returns.json").read_bytes())
    copied = []
    commit = verify.tcp.add_bytes

    def collect(digest, leg, method, demand, part, before, after):
        copied.append(bytes(part))
        commit(digest, leg, method, demand, part, before, after)

    with patch.object(verify.tcp, "add_bytes", collect):
        observed = verify.tcp.replay(raw, frames)
    ends = {}
    consumed = 0
    for phase in observed["phases"]:
        consumed += sum(len(phase[key]) for key in
                        ("header_recv_returns", "payload_recv_returns", "frame_send_returns"))
        ends[phase["phase"]] = consumed
    return raw, copied, data[4:36].hex(), ends


class ClockFixture(Log):
    """Replay archived times while exercising the real notice readers."""
    sample = 0

    def elapsed_ns(self):
        return self.sample


def cut(raw, parts, count, challenge, *, prompt=None, marker=False, pending=False):
    log = ClockFixture()
    for row, part in zip(raw["calls"][:count], parts[:count], strict=True):
        log.returned(*row[:3], part, *row[4:])
    log.sample = raw["calls"][count - 1][5] if count else 0
    pending_call = None
    if pending:
        leg, method, demand, _, entry, end = raw["calls"][count]
        pending_call = {"leg": leg, "method": method, "demand": demand, "entered_ns": entry}
        log.sample = (entry + end) // 2
    with pipes() as (reader, writers):
        recorder = Recorder(reader, log, ADDRESS)
        if prompt is not None:
            notice = collector.PromptNotice(ADDRESS, prompt)
            collector.publish(notice, *writers)
            check(recorder.poll_prompt(), notice)
        if marker:
            notice = collector.LocalCompletion(ADDRESS)
            collector.publish(notice, *writers)
            check(recorder.poll_completion(), notice)
        socket_bytes, protected = recorder.stop(LAUNCH, challenge, pending_call)
        check(recorder.poll_prompt(), None)
        check(recorder.poll_completion(), None)
    return socket_bytes, protected


def stop_with_partial_notice():
    log = Log()
    with pipes() as (reader, writers):
        recorder = Recorder(reader, log, ADDRESS)
        collector.publish(collector.PromptNotice(ADDRESS, False), *writers)
        check(recorder.poll_prompt(1), None)
        raw, journal = recorder.stop(LAUNCH)
        check(validate(raw, journal, None), {"prompt": None, "local_completion": None,
                                            "service_confirmation": None, "pending_call": None,
                                            "returned_calls": 0, "challenge_bytes_observed": 0})


def stop_with_partial_socket():
    log = Log()
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen(1)
        with socket.create_connection(listener.getsockname(), timeout=1) as client:
            observer, _ = listener.accept()
            with observer, pipes() as (reader, _):
                observer.settimeout(1)
                client.sendall(b"\x00\x00")
                live = verify.tcp.ObservedSocket(observer, verify.tcp.CLIENT, log, time.monotonic() + 1)
                check(live.recv(4), b"\x00\x00")
                raw, journal = Recorder(reader, log, ADDRESS).stop(LAUNCH)
                result = validate(raw, journal, None)
                check((result["returned_calls"], result["prompt"], result["pending_call"]), (1, None, None))


def main():
    stop_with_partial_notice()
    stop_with_partial_socket()
    archive, parts, challenge, ends = archived()
    raw, journal = cut(archive, parts, ends["second"], challenge, prompt=False)
    check(validate(raw, journal, challenge)["prompt"], False)
    for pending in (False, True):
        at = ends["response"] - int(pending)
        raw, journal = cut(archive, parts, at, challenge, prompt=True, marker=True, pending=pending)
        result = validate(raw, journal, challenge)
        check((result["prompt"], result["local_completion"], result["service_confirmation"]), (True, True, None))
        check(result["returned_calls"], at)
        check(result["pending_call"] is not None, pending)
    raw, journal = cut(archive, parts, ends["receipt"], challenge, prompt=True)
    result = validate(raw, journal, challenge)
    check((result["prompt"], result["local_completion"], result["service_confirmation"]), (True, None, None))
    raw, journal = cut(archive, parts, ends["receipt"], challenge)
    if validate(raw, journal, challenge)["prompt"] is not None:
        raise ValueError("inferred an unread notice from wire progress")

    raw, future = cut(archive, parts, ends["response"], challenge, prompt=True, marker=True)
    wrong_notice = deepcopy(future)
    wrong_notice["observations"][1]["received_ns"] += 1
    reject(raw, wrong_notice, challenge, "notice was outside the reached stop")
    wrong_byte = deepcopy(future)
    wrong_byte["returned_parts"][0] = "0f" * 4
    reject(raw, wrong_byte, challenge, "different reached socket operation or demand")
    wrong_payload = deepcopy(future)
    wrong_payload["returned_parts"][1] = "00" * 32
    reject(raw, wrong_payload, challenge, "different challenge on the original stream")
    wrong_receipt = deepcopy(future)
    wrong_receipt["observations"].pop(0)
    reject(raw, wrong_receipt, challenge, "completion notice has no causal original cut")
    wrong_confirmation = deepcopy(future)
    wrong_confirmation["observations"][1]["event"] = "service_confirmation"
    reject(raw, wrong_confirmation, challenge, "unexpected protected event type")
    changed_clock = json.loads(raw)
    changed_clock["calls"][0][4] -= 1
    changed_raw = json.dumps(changed_clock).encode()
    wrong_clock = dict(future, socket_returns_sha256=verify.sha(changed_raw))
    reject(changed_raw, wrong_clock, challenge, "different original socket-log byte commitment")
    raw, pending = cut(archive, parts, ends["second"] - 1, challenge, pending=True)
    pending["pending_call"]["demand"] += 1
    reject(raw, pending, challenge, "pending invocation belongs to another cut")
    raw, refused = cut(archive, parts, ends["request"], challenge, prompt=False)
    reject(raw, refused, challenge, "prompt notice has no causal original cut")

    full, complete = cut(archive, parts, len(archive["calls"]), challenge, prompt=True, marker=True)
    check(json.loads(full), archive)
    check(validate(full, complete, challenge)["service_confirmation"], None)
    paths = [HERE / "verify.py", HERE / "record.py", HERE / "check.py", Path(collector.__file__),
             Path(ingress.__file__), Path(verify.tcp.__file__), ARCHIVE / "public-frames.bin",
             ARCHIVE / "socket-returns.json", verify.POLICY_FILE, verify.QUALIFIER, QUALIFIED]
    return {
        "live_x86_stop_witness": False, "matched_original_archive": True,
        "checked": ["actual split ingress stopped without publishing", "explicit refusal",
                    "live loopback short read then stop", "original socket digest",
                    "reached pending send", "local completion with service unresolved",
                    "unread ingress and missing completion", "terminal socket return"],
        "rejected": ["future notice", "changed socket row", "crossed challenge",
                     "local completion without prompt", "substituted service confirmation",
                     "changed clock after rebinding file hash", "wrong pending demand",
                     "false notice with request bytes"],
        "inputs_sha256": {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
                          for path in paths},
    }


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
