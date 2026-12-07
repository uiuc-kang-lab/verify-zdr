#!/usr/bin/env python3
"""Replay the archived two-client cut over a real packet worker and locked Snow game."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PINS = {
    "proof/blocked-client-continuations/evidence.json":
        "c6a40d8eaa65814c7a1e601c185dea5ab050c0c290f15b91064b7b7899e810d6",
    "proof/overlapping-packet-arbiter/evidence.json":
        "761c237ddfd962349e686110bb53b0b51a19ed8897982ac417f19d4240de9792",
    "proof/noise-packets/native_relay_evidence.json":
        "be4e9d2a698f3084796270c470656878c90af20efe621507c6754c73caf74eee",
}


def require(value, reason):
    if not value:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check_pin(path, expected):
    require(sha(path.read_bytes()) == expected, f"source pin differs for {path.name}")


def audited_parents(root):
    docs = []
    for name, value in PINS.items():
        check_pin(root / name, value)
        doc = json.loads((root / name).read_bytes())
        for source, pin in doc.get("inputs_sha256", doc.get("input_sha256", {})).items():
            check_pin(root / source, pin)
        docs.append(doc)
    return docs


def build(root, work, arbiter, snow_parent):
    sys.path[:0] = [str(root / "proof/overlapping-packet-arbiter"), str(root / "proof/noise-packets")]
    from build import stage
    import check_native_relay as relay
    from check_executable_observer import capture

    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    check_pin(verus, arbiter["tools_sha256"]["verus"])
    rust = subprocess.check_output(["rustc", "-vV"], text=True).strip()
    require(rust == arbiter["rustc"].strip(), "wrong pinned Rust compiler")
    sandbox = work / "snow"
    _, base = relay.build(sandbox, verus, "rustc", "cargo")
    require(base == snow_parent["build"], "different native Snow game stage")
    entry = stage(work / "worker", root)
    for name, value in arbiter["staged_sha256"].items():
        check_pin(entry.with_name(name), value)
    lookup = ["-L", f"dependency={verus.parent}", "-L", f"dependency={sandbox}"]
    capture(["rustc", "--edition=2021", "--crate-name", "application_scheduler", "--crate-type",
             "rlib", *lookup, "--extern", f"vstd={verus.parent}/libvstd.rlib", "--out-dir", sandbox,
             entry], sandbox)
    shutil.copyfile(HERE / "replay.rs", sandbox / "native_relay_vectors.rs")
    libs = [flag for name in ("application_scheduler", "length_dummy", "confined_boundary")
            for flag in ("--extern", f"{name}={sandbox}/lib{name}.rlib")]
    capture(["cargo", "rustc", "--bin", "native-relay", "--locked", "--offline", "--release",
             "--target-dir", sandbox / "target", "--", *lookup, *libs], sandbox)
    return sandbox / "target/release/native-relay", {
        "snow_game_sha256": base["staged_snow_game_sha256"],
        "registry_packages": base["registry_packages"],
        "arbiter_staged_sha256": arbiter["staged_sha256"],
        "game_sha256": arbiter["game_sha256"],
        "rustc": rust,
    }

PORTS = [
    "InitiatorReceive", "InitiatorSend", "ResponderReceive", "ResponderSend",
    "InitiatorFirst", "ResponderFlight", "InitiatorFinish",
]
REQUEST = (b"\x01" + bytes(8) + b"A").hex()
RECORD = (b"\x02" + bytes(8) + b"\x00public").hex()


def frame(data):
    body = bytes.fromhex(data)
    return (len(body).to_bytes(4, "big") + body).hex()


def receipt(cipher):
    return sha(bytes.fromhex(cipher))


def decoded(blob):
    """Decode a bounded trace. Unrecognized output cannot be silently dropped."""
    result = []
    for line in blob.decode("ascii").splitlines():
        fields = line.split()
        name, *args = fields
        if name == "CALL":
            lane, session, port, raw, kind, out = args
            require(port in PORTS and kind in ("finished", "flight", "receipt", "silent", "cipher"),
                    "unknown game call or return")
            result.append((name, int(lane), int(session), port, raw, kind, out))
        elif name == "WIRE":
            lane, direction, data = args
            require(direction in ("to", "from") and bytes.fromhex(data).hex() == data, "invalid wire")
            result.append((name, int(lane), direction + " client", data))
        elif name == "STATE":
            label, *values = args
            counts = [list(map(int, column.split(","))) for column in values]
            require([len(column) for column in counts] == [7, 7, 7, 2, 2], "wrong counter dimensions")
            result.append((name, label, *counts))
        elif name == "DELIVER":
            lane, record = args
            result.append((name, int(lane), record))
        elif name in ("READ_STOP", "AUTH_REJECT"):
            lane, = args
            result.append((name, int(lane)))
        elif fields == ["CUT"]:
            result.append((name,))
        else:
            raise ValueError(f"unknown worker output {name}")
    return result


def state(label, a, b, sent, received):
    return ("STATE", label, [x + y for x, y in zip(a, b)], a, b, sent, received)


def common(blob, profile):
    cut = profile["cut"]
    trace = decoded(blob)
    transfers = [list(row[1:]) for row in trace if row[0] == "WIRE"]
    require(transfers == cut["peer_transfers"], "ordered native wire prefix")
    require([row[:2] for row in transfers] == [
        [0, "from client"], [0, "to client"], [0, "from client"], [0, "to client"],
        [1, "from client"], [1, "to client"], [1, "from client"], [1, "to client"], [1, "from client"]
    ], "unexpected physical transfer ordering")

    waiting = cut["waiting"]
    other = cut["other_client"]
    marks = profile["emissions_through_cut"]
    split = cut["first_hold_word_length"]
    require(len(marks) == len(cut["watched_word"]) and
            list(filter(None, marks[:split])) == list(range(1, 6)) and
            list(filter(None, marks[split:])) == list(range(1, 12)), "native seal/open cut")
    pending, done = [0] + [1]*6, [1]*7
    expected = []
    sealed = None
    for lane, start in [(0, 0), (1, 4)]:
        first, second, request, delivered = [row[2] for row in transfers[start:start+4]]
        def call(port, raw, kind, out):
            return ("CALL", lane, lane if port.startswith("Initiator") else 0, port, raw, kind, out)
        def wire(n):
            return ("WIRE", *transfers[start+n])
        expected += [call("InitiatorFirst", "-", "flight", first[8:]), wire(0),
                     call("ResponderFlight", first[8:], "flight", second[8:]), wire(1),
                     call("InitiatorFinish", second[8:], "finished", "-"),
                     call("InitiatorSend", REQUEST, "cipher", request[8:]), wire(2),
                     call("ResponderReceive", request[8:], "silent", "-")]
        seals = [row[-1] for row in trace if row[:4] == ("CALL", lane, 0, "ResponderSend")]
        require(len(seals) == 1, "exactly one actual service ciphertext per lane")
        cipher, = seals
        expected += [call("ResponderSend", RECORD, "cipher", cipher), wire(3)]
        if lane == 0:
            sealed = cipher
            require(frame(cipher)[:-2] == delivered and waiting["pending_read_length"] == 1 and
                    waiting["receipt_bytes"] == 0 and waiting["private_result_ready"] is False,
                    "one missing framed response byte")
            expected.append(state("hold", pending, [0]*7, [waiting["sent"], 0], [waiting["received"], 0]))
        else:
            require(frame(cipher) == delivered and frame(receipt(cipher)) == transfers[8][2],
                    "complete peer response and receipt bytes")
            require(other["complete_status"] and other["private_record_length"] == len(bytes.fromhex(RECORD)) and
                    RECORD[:20] == other["private_record_prefix_hex"] and
                    receipt(transfers[8][2]) == other["receipt_sha256"], "native peer result")
            expected += [call("InitiatorReceive", cipher, "receipt", receipt(cipher)), wire(4),
                         ("DELIVER", 1, RECORD)]
    expected += [state("cut", pending, done, [waiting["sent"], other["guest_socket_sent"]],
                       [waiting["received"], other["guest_socket_received"]]), ("CUT",)]
    require(trace == expected, "common actual calls, quota counts, delivery order or counters")
    return sealed, {
        "hold": states(expected, "hold"), "cut": states(expected, "cut"),
        "transfers": transfers, "native_pending_read_length": waiting["pending_read_length"],
        "native_private_result_ready": waiting["private_result_ready"],
        "native_receipt_bytes": waiting["receipt_bytes"],
        "peer_delivered_record": RECORD, "peer_receipt_frame": transfers[8][2],
        "worker_cut_sha256": sha(blob),
    }


def states(rows, label):
    matches = [row for row in rows if row[:2] == ("STATE", label)]
    require(len(matches) == 1, "missing counter snapshot")
    _, _, quota, lane0, lane1, sent, received = matches[0]
    return {"worker_quota": quota, "actual_backend_by_lane": [lane0, lane1],
            "client_sent": sent, "client_received": received}


def continuation(blob, case, native, cipher, comparison):
    trace = decoded(blob)
    expected = []
    edge = native["peer_continuation"]
    result = native["result"]
    tail_receipt = None
    pending = [0] + [1]*6
    if case == "close":
        require(edge == ["peer write EOF"] and result["private_error"] == 3 and
                result["receipt_bytes"] == 0 and len(native["watched_suffix"]) == 1,
                "native I/O stop")
        expected.append(("READ_STOP", 0))
    else:
        require(edge[0] == "to client" and len(bytes.fromhex(edge[1])) == 1, "native octet")
        part = comparison["transfers"][3][2][8:] + edge[1]
        require(len(bytes.fromhex(part)) == 32 and (part == cipher) == (case == "complete"),
                "actual service ciphertext versus the archived continuation")
        expected.append(("WIRE", 0, edge[0], edge[1]))
        pending = [1]*7
        if case == "complete":
            tail_receipt = frame(receipt(part))
            require(result["complete_status"] and result["private_record_length"] == len(bytes.fromhex(RECORD))
                    and RECORD[:20] == result["private_record_prefix_hex"] and
                    receipt(tail_receipt) == result["receipt_sha256"] and
                    len(bytes.fromhex(tail_receipt)) == result["receipt_bytes"], "native final receipt")
            expected += [("CALL", 0, 0, "InitiatorReceive", part, "receipt", receipt(part)),
                         ("WIRE", 0, "from client", tail_receipt), ("DELIVER", 0, RECORD)]
        else:
            require(case == "corrupt" and result["private_error"] == 1 and result["receipt_bytes"] == 0,
                    "native authenticated-open rejection")
            expected += [("CALL", 0, 0, "InitiatorReceive", part, "silent", "-"), ("AUTH_REJECT", 0)]
    cut = comparison["cut"]
    expected.append(state("final", pending, [1]*7, [result["guest_socket_sent"], cut["client_sent"][1]],
                          [result["guest_socket_received"], cut["client_received"][1]]))
    require(trace == expected, "suffix actual game operand, outcome, quota or bytes")
    return {"peer_continuation": edge, "native_result": result, "after": states(trace, "final"),
            "client_receive_calls": [list(row[3:]) for row in trace if row[0] == "CALL"],
            "released_record": RECORD if case == "complete" else None, "receipt_frame": tail_receipt,
            "worker_suffix_sha256": sha(blob)}


def cut_stream(child):
    import selectors
    import time

    deadline = time.monotonic() + 20
    prefix = bytearray()
    with selectors.DefaultSelector() as selector:
        selector.register(child.stdout, selectors.EVENT_READ)
        while not prefix.endswith(b"\nCUT\n"):
            remaining = deadline - time.monotonic()
            require(remaining > 0 and selector.select(remaining), "worker timed out before CUT")
            block = os.read(child.stdout.fileno(), 8192)
            require(block and len(prefix) + len(block) < 32768, "incomplete or unbounded cut report")
            prefix.extend(block)
    require(child.poll() is None, "worker terminated before receiving its continuation")
    return bytes(prefix)


def negative_controls(prefix, tails, profile, cipher, comparison):
    checks = {}
    def reject(label, test, reason):
        try:
            test()
        except ValueError as exc:
            require(str(exc) == reason, f"wrong rejection for {label}: {exc}")
            checks[label] = reason
        else:
            raise ValueError("accepted changed observation: " + label)
    def change(blob, old, new):
        require(blob.count(old) == 1, "ambiguous test mutation")
        return blob.replace(old, new)
    cut_counters = b"STATE cut 1,2,2,2,2,2,2"
    early = change(prefix, cut_counters, b"STATE cut 2,2,2,2,2,2,2")
    reject("charge_first_open_at_cut", lambda: common(early, profile),
           "common actual calls, quota counts, delivery order or counters")
    short = change(prefix, b"WIRE 0 to " + comparison["transfers"][3][2].encode() + b"\n",
                   b"WIRE 0 to " + frame(cipher).encode() + b"\n")
    reject("count_unsent_final_octet_at_cut", lambda: common(short, profile),
           "ordered native wire prefix")
    for label, name, old, new in [
        ("drop_charge_for_silent_return", "corrupt", b"STATE final 2,2", b"STATE final 1,2"),
        ("credit_a_response_open_on_EOF", "close", b"STATE final 1,2", b"STATE final 2,2"),
        ("attribute_success_to_other_client", "complete", b"DELIVER 0", b"DELIVER 1"),
        ("replace_rejected_open_operand_with_emitted_ciphertext", "corrupt",
         b"InitiatorReceive " + (cipher[:-2] + "55").encode(), b"InitiatorReceive " + cipher.encode()),
    ]:
        mutated = change(tails[name], old, new)
        reject(label, lambda: continuation(mutated, name, profile["continuations"][name], cipher, comparison),
               "suffix actual game operand, outcome, quota or bytes")
    return checks


def monitor_build(root, work, native):
    """Compile the same public instruction decoder used by the native parent."""
    import re

    name = "proof/client-access-monitor/evidence.json"
    check_pin(root / name, native["parents_sha256"][name])
    doc = json.loads((root / name).read_bytes())
    prefix = "proof/client-provider-prefixes/evidence.json"
    check_pin(root / prefix, doc["parents_sha256"][prefix])
    graph = json.loads((root / prefix).read_bytes())
    monitor_dir = work / "public-monitor"
    monitor_dir.mkdir()
    for src, dest, pins in [
        ("proof/client-provider-prefixes/prefix.rs", "graph.rs", graph),
        ("proof/client-access-monitor/driver.rs", "main.rs", doc),
        ("proof/client-access-monitor/monitor.rs", "monitor.rs", doc)
    ]:
        check_pin(root / src, pins["inputs_sha256"][src])
        shutil.copyfile(root / src, monitor_dir / dest)
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    for filename, pin in doc["tools_sha256"].items():
        check_pin(verus.parent / filename, pin)
    exe = monitor_dir / "observe"
    process = subprocess.run([verus, "--num-threads", "1", "--triggers-mode", "silent", "--no-cheating",
                              "--compile", "-o", exe, monitor_dir / "main.rs"], cwd=monitor_dir, text=True,
                             capture_output=True, timeout=240)
    log = process.stdout + process.stderr
    count = re.search(r"^verification results:: (\d+) verified, 0 errors$", log, re.M)
    require(process.returncode == 0 and count and "partial verification" not in log, log)
    require(int(count[1]) == native["strict_monitor_obligations"] == doc["strict_verus"] and
            native["certificate_sha256"] == doc["certificate_sha256"], "public monitor identity")
    return exe


def native_counts(exe, word, snapshot, expected_verdicts, archived=None):
    fields = ["observe", "2", str(len(word)), *(str(x) for row in word for x in row)]
    out = subprocess.check_output([exe], input=" ".join(fields), text=True, timeout=10)
    marks = list(map(int, out.split()))
    require(len(marks) == len(word) and (archived is None or marks == archived), "native monitor marks")
    slot = None
    owners = [[], []]
    for (tag, value), mark in zip(word, marks):
        if tag == 0:
            require(value in (0, 1) and mark == 0, "native selection")
            slot = value
        else:
            require(tag == 1 and slot is not None, "unaddressed native access")
            if mark:
                owners[slot].append(mark)
    counters = []
    for lane, (seen, verdict) in enumerate(zip(owners, expected_verdicts)):
        # Public monitor marks are the selected call, return, and result transfer PCs.
        receive, send = snapshot["actual_backend_by_lane"][lane][:2]
        expected = list(range(1, 6)) if send else []
        if receive:
            require(verdict in ("accept", "reject"), "native response disposition required")
            expected += [6, 7, 8, 9, 10, 11 if verdict == "accept" else 12]
        require(seen == expected, "addressed native events disagree with actual backend calls")
        counters.append({
            "adapter_seal_issues_returns": [seen.count(1), seen.count(5)],
            "snow_encrypt_issues_returns": [seen.count(2), seen.count(3)],
            "adapter_open_issues_returns": [seen.count(6), seen.count(10)],
            "snow_decrypt_issues_returns": [seen.count(7), seen.count(8)],
            "accept_reject": [seen.count(11), seen.count(12)],
        })
    return counters


def run(binary, native, monitor):
    from contextlib import ExitStack
    from query_resources import underlying

    require(set(native["profiles"]) == {"max", "cortex-a53"}, "native CPU coverage")
    profile = native["profiles"]["max"]
    require(profile == native["profiles"]["cortex-a53"], "native profile divergence")
    game = underlying()["game_sha256"]
    processes = []
    prefixes = []
    report = {}
    tails = {}
    with ExitStack() as children:
        # The children get identical argv, empty environment, and independent pipes.
        # No continuation is assigned or written until every child has reported its cut.
        for _ in range(3):
            child = subprocess.Popen([binary], env={}, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                     stderr=subprocess.PIPE, bufsize=0)
            children.enter_context(child)
            children.callback(lambda p=child: p.kill() if p.poll() is None else None)
            processes.append(child)
            prefixes.append(cut_stream(child))
        prefix = prefixes[0]
        require(prefixes == [prefix]*3, "prefix depends on a future continuation")
        cipher, comparison = common(prefix, profile)
        word = profile["cut"]["watched_word"]
        hold = profile["cut"]["first_hold_word_length"]
        comparison["native_calls_hold"] = native_counts(monitor, word[:hold], comparison["hold"], [None, None],
                                                        profile["emissions_through_cut"][:hold])
        comparison["native_calls_cut"] = native_counts(monitor, word, comparison["cut"], [None, "accept"],
                                                       profile["emissions_through_cut"])
        print("Committed common Snow cut " + sha(prefix) + " before supplying any suffix",
              file=sys.stderr, flush=True)
        for case, child in zip(("complete", "corrupt", "close"), processes):
            case_record = profile["continuations"][case]
            edge = case_record["peer_continuation"]
            token = edge[1] if edge[0] == "to client" else "EOF"
            output, error = child.communicate((token+"\n").encode(), timeout=20)
            require(child.returncode == 0 and not error, "worker failed: " + error.decode())
            report[case] = continuation(output, case, case_record, cipher, comparison)
            verdict = {"complete": "accept", "corrupt": "reject", "close": None}[case]
            report[case]["native_calls_after"] = native_counts(
                monitor, word + case_record["watched_suffix"], report[case]["after"], [verdict, "accept"]
            )
            tails[case] = output
    return comparison, report, negative_controls(prefix, tails, profile, cipher, comparison), game


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", type=Path, default=HERE.parents[1])
    parser.add_argument("--check", action="store_true", help="require byte-identical frozen evidence")
    args = parser.parse_args()
    root = args.sources.resolve()
    native, arbiter, snow = audited_parents(root)
    with tempfile.TemporaryDirectory() as temp:
        binary, metadata = build(root, Path(temp), arbiter, snow)
        monitor = monitor_build(root, Path(temp), native)
        cut, tails, controls, game = run(binary, native, monitor)
    require(game == metadata["game_sha256"], "different actual packet game")
    result = {
        "schema": "blocked-client-packet-replay-v1",
        "parents_sha256": PINS, "inputs_sha256": {
            "proof/blocked-client-packet-replay/" + name: sha((HERE / name).read_bytes())
            for name in ("README.md", "check.py", "replay.rs")
        },
        "build": metadata, "ports_in_count_order": PORTS,
        "strict_native_monitor_obligations_replayed": native["strict_monitor_obligations"],
        "native_profiles": sorted(native["profiles"]), "native_client_sha256": native["client_sha256"],
        "native_runner_sha256": native["runner_sha256"], "common_cut": cut,
        "continuations": tails, "observation_controls": controls,
        "scope": {"workers_per_execution": 1, "shared_contexts": 2, "live_worker_processes_at_commit": 3,
                  "all_cuts_validated_before_any_suffix": True, "public_fixed_test_inputs": True,
                  "deployment_schedule_law": None, "production_probability": None},
    }
    output = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
    if args.check:
        require(output == (HERE / "evidence.json").read_bytes(), "frozen replay differs")
        print("Verified common cut and three continuations. Receipt " + sha(output))
    else:
        sys.stdout.buffer.write(output)


if __name__ == "__main__":
    main()
