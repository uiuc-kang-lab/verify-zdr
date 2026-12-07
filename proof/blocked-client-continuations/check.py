#!/usr/bin/env python3
"""Observe an unfinished receive while a different native client completes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import socket
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PAIRED = "proof/two-client-access-observation/evidence.json"
PAIRED_SHA = "5f0262f9761784f5ad9ec22f9f9db1a4420315b6f0c183e148e1d9aec67a4680"
CASES = {"complete": "success", "close": "partial_body", "corrupt": "rejected_open"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def run_until_exit(client, observations):
    while client.advance_to_watch():
        client.execute_watch(observations)


def exchange(held, client, slot, transcript, partial):
    first, second, request, response, receipt = client.frames
    def receive(data):
        transcript.append([slot, "from client", held.matched(client.peer, data).hex()])
    def send(data):
        client.peer.sendall(data)
        transcript.append([slot, "to client", data.hex()])

    receive(first)
    send(second)
    receive(request)
    send(response[:-1] if partial else response)
    if not partial:
        receive(receipt)


def still_blocked(held, client, running):
    first, second, request, response, _ = client.frames
    consumed = len(second) + len(response) - 1
    def pending():
        return held.pending_read(client.log.read_text(), client.fd, consumed, 1)
    held.wait_until(pending, client.child, "unanswered one-byte receive")
    held.quiet(client.peer, client.child)
    sent = sum(held.counts(client.log.read_text(), "sendto", client.fd))
    require(sent == len(first + request) and not running.done() and pending(),
            "the guest left the common blocked cut")
    return {"received": consumed, "sent": sent, "pending_read_length": 1,
            "private_result_ready": False, "receipt_bytes": 0}


def failure(held, client, case):
    raw, _ = client.child.communicate(timeout=20)
    error = {"close": 3, "corrupt": 1}[case]
    require(client.child.returncode == 0 and len(raw) == 34 and raw[:2] == bytes([1, error]),
            "unexpected original client error")
    require(client.peer.recv(1) == b"", "unexpected public bytes after failed request")
    first, second, request, response, _ = client.frames
    trace = client.log.read_text()
    reads = held.counts(trace, "recvfrom", client.fd)
    require(sum(reads) == len(second + response) - (case == "close") and
            (0 in reads) == (case == "close") and
            sum(held.counts(trace, "sendto", client.fd)) == len(first + request),
            "unexpected socket totals or EOF on failure")
    return {"private_error": error, "guest_socket_sent": len(first + request),
            "guest_socket_received": sum(reads), "receipt_bytes": 0}


def capture(cpu, case, work, args, guest, fixtures, watched, paired, held, stub):
    wire, blocked_word, other_word = [], [], []
    with ExitStack() as resources:
        blocked, other = [paired.Client(resources, held, stub, work, cpu, slot, args, guest,
                                        fixture, watched) for slot, fixture in enumerate(fixtures)]
        require(blocked.child.pid != other.child.pid, "expected two live guests")
        with ThreadPoolExecutor(max_workers=2) as pool:
            waiting = pool.submit(run_until_exit, blocked, blocked_word)
            exchange(held, blocked, 0, wire, partial=True)
            before = still_blocked(held, blocked, waiting)
            first_prefix = blocked_word.copy()
            require(other.read_pc() == other.pc and not other.done, "second guest ran early")
            other_run = pool.submit(run_until_exit, other, other_word)
            exchange(held, other, 1, wire, partial=False)
            other_run.result(timeout=20)
            other_result = held.completed(other.peer, other.child, other.fd, other.log, other.frames)
            after = still_blocked(held, blocked, waiting)
            require(before == after and first_prefix == blocked_word,
                    "first guest progressed while the other completed")
            # Only the monitored instructions are ordered here. The blocked slot has
            # an outstanding continue command and a genuinely unfinished socket call.
            prefix = [(0, 0), *first_prefix, (0, 1), *other_word]
            if case == "close":
                blocked.peer.shutdown(socket.SHUT_WR)
                suffix = ["peer write EOF"]
            else:
                last = blocked.frames[3][-1] ^ (case == "corrupt")
                blocked.peer.sendall(bytes([last]))
                suffix = ["to client", bytes([last]).hex()]
            if case == "complete":
                held.matched(blocked.peer, blocked.frames[4])
            waiting.result(timeout=20)
            if case == "complete":
                result = held.completed(blocked.peer, blocked.child, blocked.fd, blocked.log, blocked.frames)
                result["receipt_bytes"] = len(blocked.frames[4])
            else:
                result = failure(held, blocked, case)
    return ({"watched_word": prefix, "peer_transfers": wire, "waiting": after,
             "other_client": other_result, "first_hold_word_length": 1 + len(first_prefix)},
            {"watched_suffix": [(0, 0), *blocked_word[len(first_prefix):]],
             "peer_continuation": suffix, "result": result})


def validate(monitor, exe, reference, common, cases):
    prefix = common["watched_word"]
    first = common["first_hold_word_length"]
    expected = {name: [int(pc, 16) for pc in data["instruction_locations"]]
                for name, data in reference.items()}
    require(prefix == [(0, 0), *((1, pc) for pc in expected["partial_body"]),
                       (0, 1), *((1, pc) for pc in expected["success"])],
            "incorrect monitored word through the other client's completion")
    require(first == len(expected["partial_body"]) + 1 and common["waiting"] ==
            {"received": 87, "sent": 82, "pending_read_length": 1, "private_result_ready": False,
             "receipt_bytes": 0}, "wrong partial-read cut")
    emits = monitor.monitor(exe, 2, prefix)
    require([m for m in emits[:first] if m] == list(range(1, 6)) and
            [m for m in emits[first:] if m] == list(range(1, 12)),
            "incorrect blocked or completed client at the cut")
    for name, record in cases.items():
        expected_tail = expected[CASES[name]][len(expected["partial_body"]):]
        require(record["watched_suffix"] == [(0, 0), *((1, pc) for pc in expected_tail)],
                "incorrect watched suffix for " + name)
        word = prefix + record["watched_suffix"]
        marks = monitor.monitor(exe, 2, word)
        require(marks[:len(prefix)] == emits, "later decision changed earlier emissions")
        terminal = [m for m in marks[len(prefix):] if m]
        expected_marks = [] if name == "close" else [6, 7, 8, 9, 10, 11 if name == "complete" else 12]
        require(terminal == expected_marks, "wrong authentication verdict at completion")
    return emits


def evidence(args, work):
    root = args.sources.resolve()
    require(sha(root / PAIRED) == PAIRED_SHA, "different paired-client receipt")
    paired_doc = json.loads((root / PAIRED).read_bytes())
    for path, digest in paired_doc["inputs_sha256"].items():
        require(sha(root / path) == digest, "different paired-client source")
    paired = load(root / "proof/two-client-access-observation/check.py", "paired_clients")
    docs = paired.pins(root)
    parent = docs[paired.MONITOR]
    held = paired.load(root / "proof/paused-native-client/check.py", "held_client")
    vector = paired.load(root / paired.VECTORS, "paired_inputs")
    sys.path.insert(0, str(root / "proof/client-access-monitor"))
    monitor = paired.load(root / "proof/client-access-monitor/check.py", "public_monitor")
    import observe
    sys.path.insert(0, str(root / "proof/nsm-issuer"))
    from wire_vectors import Guest
    tools = {name: sha(getattr(args, name)) for name in ("qemu", "lld", "clang")}
    held.checked_inputs(root, tools)
    require(tools == parent["native_tools_sha256"] and sha(args.client) == parent["client_sha256"],
            "different selected client or native tools")
    for path, digest in parent["tools_sha256"].items():
        require(sha(args.verus.parent / path) == digest, "different verifier")
    exe, _, count = monitor.compile_checker(work, args.verus)
    graph = docs["proof/client-provider-prefixes/evidence.json"]
    _, start, masks, pcs, edges, targets = monitor.native_graph(args.client, graph)
    packet = monitor.serialize(start, masks, pcs, edges)
    require(count == parent["strict_verus"] and paired.digest(packet.encode()) == parent["certificate_sha256"]
            and monitor.checked_input(exe, packet) == ["certificate accepted"], "incorrect monitor")
    watched = set(targets) | {monitor.sites.REQUEST}
    guest, _ = observe.build(args.client, work, args.clang, args.lld, root)
    require(sha(guest) == paired_doc["runner_sha256"], "different post-approval runner")
    profiles = {}
    for cpu in ("max", "cortex-a53"):
        fixtures = [paired.synthetic_session(slot, cpu, docs[paired.ARCHIVE], vector, held)
                    for slot in (0, 1)]
        cases = {}
        common = None
        for case in CASES:
            cut, suffix = capture(cpu, case, work, args, guest, fixtures, watched, paired, held, Guest)
            if common is None:
                common = cut
            require(cut == common, "different native prefix before the continuation")
            cases[case] = suffix
        emits = validate(monitor, exe, parent["executions"][cpu], common, cases)
        controls = {}
        from copy import deepcopy
        for name, change in (
            ("premature first opening", lambda c, s: c["watched_word"].insert(
                c["first_hold_word_length"], (1, 0x5137d0))),
            ("completed read marked pending", lambda c, s: c["waiting"].update(pending_read_length=0)),
            ("use accepting suffix after a bad tag", lambda c, s: s["corrupt"].update(
                watched_suffix=s["complete"]["watched_suffix"])),
        ):
            altered_cut, altered_cases = deepcopy(common), deepcopy(cases)
            change(altered_cut, altered_cases)
            try:
                validate(monitor, exe, parent["executions"][cpu], altered_cut, altered_cases)
            except ValueError:
                controls[name] = "rejected"
            else:
                raise ValueError("accepted control " + name)
        profiles[cpu] = {"cut": common, "emissions_through_cut": emits, "continuations": cases,
                         "negative_controls": controls}
    require(profiles["max"] == profiles["cortex-a53"], "CPU profiles differ")
    return {"schema": 1, "parents_sha256": {PAIRED: PAIRED_SHA, paired.MONITOR: paired.PINS[paired.MONITOR],
                                           paired.PAUSED: paired.PINS[paired.PAUSED]},
            "inputs_sha256": {"proof/blocked-client-continuations/" + f: sha(HERE / f)
                              for f in ("check.py", "README.md")}, "client_sha256": sha(args.client),
            "runner_sha256": sha(guest), "certificate_sha256": parent["certificate_sha256"],
            "native_tools_sha256": tools, "strict_monitor_obligations": count, "profiles": profiles,
            "scope": {"held_by": "unfinished native recvfrom", "simultaneously_live_guests": 2,
                      "continuation_after_other_exit": True, "joint_wall_clock_law": None,
                      "deployed_observer_qualified": False, "production_probability": None}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    for name in ("clang", "lld", "qemu"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--verus", type=Path, default=os.getenv("ZDR_VERUS"))
    parser.add_argument("--sources", type=Path, default=ROOT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or provide --verus")
    for name in ("verus", "client", "clang", "lld", "qemu"):
        setattr(args, name, Path(getattr(args, name)).resolve())
    with tempfile.TemporaryDirectory(prefix="blocked-pair-") as tmp:
        data = json.dumps(evidence(args, Path(tmp)), indent=2, sort_keys=True) + "\n"
    if args.check:
        require(data == (HERE / "evidence.json").read_text(), "different native evidence")
        print("Matched all six blocked-pair native executions and their monitor projections")
    else:
        print(data, end="")
