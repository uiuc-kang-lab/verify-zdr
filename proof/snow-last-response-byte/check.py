#!/usr/bin/env python3
"""Run 257 withheld continuation choices through the same ordinary two-slot Snow program."""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from rows import expand, row_hash
from worker_build import HERE, build, need, sha

PINS = {
    "proof/blocked-client-packet-replay/evidence.json": "15367d13e76cbdd9380f904d42b372c5ae39a9b361084702db6875a2502f332e",
    "proof/queued-authentication-verdict/evidence.json": "e529fb7c7bdf8bd4d1af60f9e1f111e7a340d5d76cbd5055cd397198a548a6e4",
    "proof/client-access-monitor/evidence.json": "8fc599cab1fc8b5120f77cb21cfe16b547df7b37fc4c50305caff5acbc65e5b1",
    "proof/blocked-client-continuations/evidence.json": "c6a40d8eaa65814c7a1e601c185dea5ab050c0c290f15b91064b7b7899e810d6",
}


def measure(binary, choice, expected_prefix_sha):
    # The subprocess has no arguments, inherited test environment, or files with
    # archived continuations. No byte or EOF is supplied before CUT is flushed.
    with subprocess.Popen(
        [binary],
        env={},
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    ) as child:
        try:
            common = b""
            while not common.endswith(b"\nCUT\n"):
                line = child.stdout.readline()
                need(line and len(common) < 16000, "worker failed before common cut")
                common += line
            need(sha(common) == expected_prefix_sha, "common pre-input trace changed")

            def release(text):
                child.stdin.write(text.encode() + b"\n")
                child.stdin.flush()

            release("EOF" if choice is None else f"{choice:02x}")
            obs = []
            marks = []
            audit = []
            wire_count = 0
            final_allowed = False
            while True:
                line = child.stdout.readline()
                if not line:
                    break
                if line.startswith(b"OBS "):
                    _, tag, value, mark = line.split()
                    obs.append([int(tag), int(value)])
                    marks.append(int(mark))
                    # The sole command after the choice grants one more observable.
                    # It has no verdict, native event, reference ciphertext or branch.
                    release("NEXT")
                    final_allowed = choice is None or int(mark) in (11, 12)
                else:
                    if not final_allowed:
                        need(
                            line == f"WIRE 0 to {choice:02x}\n".encode()
                            and wire_count == 0,
                            "future verdict or unexpected output before public branch",
                        )
                        wire_count += 1
                    audit.append(line)
            child.wait(timeout=15)
            need(
                child.returncode == 0 and child.stderr.read() == b"",
                "Snow worker failed",
            )
            return common, b"".join(audit), obs, marks
        finally:
            if child.poll() is None:
                child.kill()


def snapshot(parent, raw, choice, observations, marks, start, operand_prefix):
    actual = parent.decoded(raw)
    final = parent.states(actual, "final")
    order = parent.PORTS
    calls = [v for v in actual if v[0] == "CALL"]
    sends = [v[3] for v in actual if v[:3] == ("WIRE", 0, "from client")]
    inputs = [v[3] for v in actual if v[:3] == ("WIRE", 0, "to client")]
    charged = [
        [a - b for a, b in zip(after, before)]
        for after, before in zip(
            final["actual_backend_by_lane"], start["actual_backend_by_lane"]
        )
    ]
    delta = [a - b for a, b in zip(final["worker_quota"], start["worker_quota"])]
    need(
        delta == [x + y for x, y in zip(*charged)] and len(charged) == 2,
        "aggregate worker/lane disagreement",
    )
    operand = None if choice is None else operand_prefix + f"{choice:02x}"
    if choice is None:
        need(
            not inputs and not calls and actual[:-1] == [("READ_STOP", 0)],
            "EOF invoked a game call or emitted data",
        )
        verdict = "eof"
    else:
        need(
            inputs == [f"{choice:02x}"]
            and len(calls) == 1
            and calls[0][:5] == ("CALL", 0, 0, "InitiatorReceive", operand),
            "wrong addressed Snow opening or operand",
        )
        _, _, _, _, _, kind, out = calls[0]
        first = [("WIRE", 0, "to client", f"{choice:02x}"), calls[0]]
        if kind == "receipt":
            verdict = "accept"
            need(
                out == sha(bytes.fromhex(operand))
                and sends == [parent.frame(out)]
                and actual[:-1]
                == first
                + [("WIRE", 0, "from client", sends[0]), ("DELIVER", 0, parent.RECORD)],
                "released receipt differs from genuine plaintext/record",
            )
        else:
            verdict = "reject"
            need(
                kind == "silent"
                and out == "-"
                and actual[:-1] == first + [("AUTH_REJECT", 0)],
                "rejected response released output",
            )
    wire = sends[0] if sends else ""
    row = {
        "last_byte": choice,
        "verdict": verdict,
        "watched_suffix": observations,
        "marks": marks,
        "receipt_wire_hex": wire,
        "receipt_bytes": len(bytes.fromhex(wire)),
        "receipt_wire_sha256": sha(bytes.fromhex(wire)) if wire else None,
        "response_opens": len(calls),
        "initiator_receive_delta_by_slot": [
            r[order.index("InitiatorReceive")] for r in charged
        ],
        "backend_port_deltas_by_slot": charged,
        "slot0_sent_after": final["client_sent"][0],
        "slot0_received_after": final["client_received"][0],
        "slot1_sent_after": final["client_sent"][1],
        "slot1_received_after": final["client_received"][1],
        "receive_operand_hex": operand,
    }
    check_row(row)
    return row


def check_row(row):
    eof = row["last_byte"] is None
    verdict = row["verdict"]
    need(
        verdict in ("accept", "reject", "eof") and eof == (verdict == "eof"),
        "EOF/return classification disagreement",
    )
    returned = 0 if eof else 1
    need(
        row["initiator_receive_delta_by_slot"] == [returned, 0]
        and row["response_opens"] == returned
        and row["backend_port_deltas_by_slot"] == [[returned] + [0] * 6, [0] * 7],
        "wrong consuming port or owner",
    )
    size = 36 if verdict == "accept" else 0
    need(
        row["receipt_bytes"] == size == len(bytes.fromhex(row["receipt_wire_hex"]))
        and (
            not row["receipt_wire_hex"]
            or bytes.fromhex(row["receipt_wire_hex"])[:4] == bytes.fromhex("00000020")
        )
        and row["receipt_wire_sha256"]
        == (sha(bytes.fromhex(row["receipt_wire_hex"])) if size else None),
        "invalid receipt framing or digest",
    )
    need(
        row["slot0_sent_after"] == 82 + size
        and row["slot0_received_after"] == 87 + returned
        and row["slot1_sent_after"] == 118
        and row["slot1_received_after"] == 88,
        "slot byte totals",
    )
    need(
        row["marks"]
        == ([0] if eof else [0, 6, 7, 8, 9, 10, 11 if verdict == "accept" else 12])
        and row["watched_suffix"][0] == [0, 0]
        and len(row["marks"]) == len(row["watched_suffix"])
        and all(t == 1 for t, _ in row["watched_suffix"][1:]),
        "unexpected emitted phase or slot",
    )


def controls(row_by_choice):
    import copy

    checks = {}

    def reject(label, fn, message):
        try:
            fn()
        except ValueError as exc:
            need(message in str(exc), f"wrong rejection for {label}")
            checks[label] = message
        else:
            raise ValueError("admitted " + label)

    for label, cond, key, value, msg in [
        ("charge_missing_byte", "eof", "response_opens", 1, "wrong consuming port"),
        (
            "drop_silent_open_charge",
            "reject",
            "backend_port_deltas_by_slot",
            [[0] * 7, [0] * 7],
            "wrong consuming port",
        ),
        (
            "cross_name_successful_slot",
            "accept",
            "initiator_receive_delta_by_slot",
            [0, 1],
            "wrong consuming port",
        ),
        (
            "publish_receipt_on_rejection",
            "reject",
            "receipt_wire_hex",
            "00" * 36,
            "invalid receipt",
        ),
        (
            "report_verdict_at_return",
            "accept",
            "marks",
            [0, 6, 7, 11, 9, 10, 11],
            "unexpected emitted phase",
        ),
        ("omit_framing_bytes", "accept", "slot0_sent_after", 114, "slot byte totals"),
    ]:
        r = copy.deepcopy(next(r for r in row_by_choice if r["verdict"] == cond))
        r[key] = value
        reject(label, lambda: check_row(r), msg)
    return checks


def reject_future_command(binary, expected_cut, byte, stop, attempted):
    # Exercise the production test protocol without granting its next public
    # step. A caller-supplied classification cannot advance a terminal clock.
    with subprocess.Popen(
        [binary],
        env={},
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    ) as child:
        try:
            prefix = b""
            while not prefix.endswith(b"\nCUT\n"):
                line = child.stdout.readline()
                need(
                    line and len(prefix) < 16000,
                    "negative process did not commit the common cut",
                )
                prefix += line
            need(sha(prefix) == expected_cut, "negative process has another common cut")
            child.stdin.write((f"{byte:02x}\n").encode())
            child.stdin.flush()
            seen = []
            while True:
                line = child.stdout.readline()
                if line == f"WIRE 0 to {byte:02x}\n".encode():
                    continue
                need(
                    line.startswith(b"OBS "),
                    "worker disclosed a future return before a grant",
                )
                mark = int(line.split()[-1])
                seen.append(mark)
                if mark == stop:
                    break
                child.stdin.write(b"NEXT\n")
                child.stdin.flush()
            need(seen == [0, *range(6, stop + 1)], "wrong public control prefix")
            remaining, error = child.communicate(
                (attempted + "\n").encode(), timeout=10
            )
            need(
                child.returncode != 0 and not remaining and b"NEXT" in error,
                "caller could supply a future verdict or release a receipt without NEXT",
            )
        finally:
            if child.poll() is None:
                child.kill()


def observed_marks(monitor, word):
    fields = [
        "observe",
        "2",
        str(len(word)),
        *(str(x) for event in word for x in event),
    ]
    out = subprocess.check_output(
        [monitor], input=" ".join(fields), text=True, timeout=10
    )
    return list(map(int, out.split()))


def run(root, work):
    docs = []
    for name, pin in PINS.items():
        b = (root / name).read_bytes()
        need(sha(b) == pin, "different direct parent " + name)
        docs.append(json.loads(b))
    packet, verdict, observer, archived = docs
    b, monitor, parent, native, source_digest = build(root, work, packet, observer)
    need(
        native == archived
        and verdict["snow_game_sha256"] == packet["build"]["snow_game_sha256"],
        "different joined setup",
    )
    profile = native["profiles"]["max"]
    need(
        profile == native["profiles"]["cortex-a53"], "different known prefix selection"
    )
    common_word = profile["cut"]["watched_word"]
    common_marks = profile["emissions_through_cut"]
    cut = packet["common_cut"]
    need(
        len(common_word) == len(common_marks) == 36
        and observed_marks(monitor, common_word) == common_marks,
        "wrong supplied common prefix",
    )
    common_digest = cut["worker_cut_sha256"]
    start = cut["cut"]
    prefix_hex = cut["transfers"][3][2][8:]
    rows = []
    for choice in [*range(256), None]:
        common, audit, suffix, marks = measure(b, choice, common_digest)
        if not rows:
            sealed, comparison = parent.common(common, profile)
            need(
                comparison["cut"] == start and sealed[:-2] == prefix_hex,
                "common worker operands or counts",
            )
        rows.append(snapshot(parent, audit, choice, suffix, marks, start, prefix_hex))
    # Only after all suffixes were emitted do we compare with the three earlier
    # native anchors. The original monitor separately classifies each distinct
    # generated word and all its early stopping points.
    words = set()
    for r in rows:
        for k in range(len(r["watched_suffix"]) + 1):
            words.add(
                (tuple(map(tuple, r["watched_suffix"][:k])), tuple(r["marks"][:k]))
            )
    for s, m in words:
        need(
            observed_marks(monitor, common_word + list(s)) == common_marks + list(m),
            "generated word disagrees with checked monitor",
        )
    by_code = {"accept": "A", "reject": "R", "eof": "E"}
    codes = "".join(by_code[r["verdict"]] for r in rows)
    public_valid = bytes.fromhex(sealed)[-1]
    need(
        [r["last_byte"] for r in rows if r["verdict"] == "accept"] == [public_valid]
        and codes.count("R") == 255,
        "unexpected genuine acceptance partition",
    )
    anchors = {}
    for name, d in profile["continuations"].items():
        choice = None if name == "close" else int(d["peer_continuation"][1], 16)
        r = rows[256 if choice is None else choice]
        prev = packet["continuations"][name]
        need(
            d["watched_suffix"] == r["watched_suffix"]
            and d["result"]["receipt_bytes"] == r["receipt_bytes"]
            and d["result"]["guest_socket_sent"] == r["slot0_sent_after"]
            and d["result"]["guest_socket_received"] == r["slot0_received_after"]
            and prev["after"]["client_sent"]
            == [r["slot0_sent_after"], r["slot1_sent_after"]]
            and prev["after"]["client_received"]
            == [r["slot0_received_after"], r["slot1_received_after"]],
            "different historical anchor " + name,
        )
        anchors[name] = choice
    grouped = {}
    for r in rows:
        fixed = {
            k: v for k, v in r.items() if k not in ("last_byte", "receive_operand_hex")
        }
        need(
            grouped.setdefault(r["verdict"], fixed) == fixed,
            "inconsistent outcome class",
        )
    negatives = controls(rows)
    for label, byte, stop, cmd in [
        ("future_accept_at_issue", public_valid, 7, "ACCEPT"),
        ("future_reject_after_return", public_valid ^ 1, 10, "REJECT"),
    ]:
        reject_future_command(b, common_digest, byte, stop, cmd)
        negatives[label] = "non-NEXT command rejected without another public event"
    out = {
        "schema": 1,
        "parents_sha256": PINS,
        "inputs_sha256": {
            "proof/snow-last-response-byte/" + n: sha((HERE / n).read_bytes())
            for n in (
                "check.py",
                "rows.py",
                "worker_build.py",
                "continuation.rs",
                "README.md",
            )
        },
        "common_watched_word": common_word,
        "common_watched_word_sha256": row_hash(common_word),
        "common_marks": common_marks,
        "common_worker_output_sha256": common_digest,
        "common_cut_state": start,
        "response_ciphertext_prefix_hex": prefix_hex,
        "source_game_sha256": packet["build"]["game_sha256"],
        "snow_game_sha256": packet["build"]["snow_game_sha256"],
        "rustc": packet["build"]["rustc"],
        "registry_packages": packet["build"]["registry_packages"],
        "staged_driver_sha256": source_digest,
        "monitor_certificate_sha256": native["certificate_sha256"],
        "strict_monitor_obligations": native["strict_monitor_obligations"],
        "native_client_sha256": native["client_sha256"],
        "ports_in_count_order": parent.PORTS,
        "verdict_codes": codes,
        "class_rows": grouped,
        "expanded_rows_sha256": row_hash(rows),
        "anchor_last_bytes": anchors,
        "distinct_generated_prefixes_checked": len(words),
        "semantic_controls": negatives,
        "scope": {
            "actual_snow_workers": len(rows),
            "shared_slots_per_worker": 2,
            "only_post_cut_input": "octet or EOF, then constant NEXT",
            "supplied_common_watched_prefix": True,
            "native_future_word_input": False,
            "public_fixed_fixture": True,
            "native_timing": None,
            "unsampled_sessions": None,
            "production_probability": None,
        },
    }
    need(expand(out) == rows, "lossy row compression")
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source-root", type=Path, default=HERE.parents[1])
    p.add_argument("--write", action="store_true")
    a = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="snow-last-byte-") as work:
        out = run(a.source_root.resolve(), Path(work))
    target = HERE / "evidence.json"
    if a.write:
        target.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    else:
        need(json.loads(target.read_text()) == out, "frozen software receipt differs")
    print(
        f"257 live Snow continuations passed, one accepted, 255 rejected, EOF uncharged. Receipt {sha(target.read_bytes())}"
    )


if __name__ == "__main__":
    main()
