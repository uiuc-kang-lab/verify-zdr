#!/usr/bin/env python3
"""Check the finite native completion table for the published, one-byte-short response."""

import argparse
from copy import deepcopy
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import sys
import tempfile

from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from rows import digest, reconstruct

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODEL = ROOT / "proof/model-decoder"
sys.path.insert(0, str(MODEL))
from client_application_verdict import decision
from client_response_open import route
import finish

BLOCKED = "proof/blocked-client-continuations/evidence.json"
PACKET = "proof/blocked-client-packet-replay/evidence.json"
QUEUED = "proof/queued-authentication-verdict/evidence.json"
MONITOR = "proof/client-access-monitor/evidence.json"
OPENER = "proof/model-decoder/client_response_open_evidence.json"
CALLER = "proof/model-decoder/client_application_verdict_evidence.json"
PINS = {
    BLOCKED: "c6a40d8eaa65814c7a1e601c185dea5ab050c0c290f15b91064b7b7899e810d6",
    PACKET: "15367d13e76cbdd9380f904d42b372c5ae39a9b361084702db6875a2502f332e",
    QUEUED: "e529fb7c7bdf8bd4d1af60f9e1f111e7a340d5d76cbd5055cd397198a548a6e4",
    MONITOR: "8fc599cab1fc8b5120f77cb21cfe16b547df7b37fc4c50305caff5acbc65e5b1",
    OPENER: "ca67ce14c0ef058c086db2e25ad57742c716a0da8a1bb2131abb8d52c4a87828",
    CALLER: "bb1dd507a57e50a743987d2200de329e055b74a5e1feae7bd358898537d14216",
}
GRAPH = "proof/client-provider-prefixes/evidence.json"
VECTORS = "proof/duplex-application-response/replay.py"
SOURCES = [
    VECTORS,
    GRAPH,
    "proof/client-provider-prefixes/control.py",
    "proof/client-provider-prefixes/prefix.rs",
    "proof/client-access-monitor/check.py",
    "proof/client-access-monitor/monitor.rs",
    "proof/client-access-monitor/driver.rs",
    "proof/native-client-record-sites/sites.py",
    "proof/model-decoder/client_response_open.py",
    "proof/model-decoder/client_application_verdict.py",
    "proof/model-decoder/client_second_socket.S",
    "proof/model-decoder/client_application_verdict_fixture.S",
    "experiments/static-sha256/check_primitive_vectors.py",
    *(
        "proof/native-last-response-byte/" + s
        for s in ("README.md", "check.py", "finish.S", "finish.py", "rows.py")
    ),
]
NAMES = {"A": "accept", "R": "reject", "E": "eof"}
PARENT_NAMES = {"accept": "complete", "reject": "corrupt", "eof": "close"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def classes(cpu, monitored, exe, previous, packet, valid):
    doc = previous["profiles"][cpu]
    cut = doc["cut"]
    word = cut["watched_word"]
    prefix_marks = monitored.monitor(exe, 2, word)
    require(prefix_marks == doc["emissions_through_cut"], "common monitor prefix")
    transfers = cut["peer_transfers"]
    require(
        transfers == packet["common_cut"]["transfers"] and len(word) == 36,
        "different archived two-client prefix",
    )
    receipt = b"\x00\x00\x00\x20" + hashlib.sha256(valid).digest()
    records = {}
    for verdict, old in PARENT_NAMES.items():
        obs = doc["continuations"][old]
        tail = obs["watched_suffix"]
        marks = monitored.monitor(exe, 2, word + tail)[len(word) :]
        want = (
            [] if old == "close" else [6, 7, 8, 9, 10, 11 if old == "complete" else 12]
        )
        require(marks == [0, *want], "wrong monitor marks")
        expected = receipt if old == "complete" else b""
        if old == "complete":
            require(
                obs["result"]["receipt_sha256"] == sha(expected)
                and packet["continuations"][old]["receipt_frame"] == expected.hex(),
                "actual receipt",
            )
        require(
            obs["result"]["receipt_bytes"] == len(expected), "reference receipt length"
        )
        records[verdict] = {
            "verdict": verdict,
            "watched_suffix": tail,
            "marks": marks,
            "receipt_wire_hex": expected.hex(),
            "receipt_wire_sha256": sha(expected) if expected else None,
            "receipt_bytes": len(expected),
            "slot0_sent_after": obs["result"]["guest_socket_sent"],
            "slot0_received_after": obs["result"]["guest_socket_received"],
            "response_opens": sum(pc == finish.OPEN for kind, pc in tail if kind == 1),
        }
    return records, word


def validate(runs, table, valid):
    require(len(runs) == 256, "incomplete native octet domain")
    codes = []
    for octet, path in enumerate(runs):
        name = (
            "accept"
            if path[-1:] == [finish.SOME]
            else "reject"
            if path[-1:] == [finish.NONE]
            else ""
        )
        require(
            name and name == ("accept" if octet == valid[-1] else "reject"),
            "full tag last-byte predicate",
        )
        c = table[name]
        require(
            c["watched_suffix"] == [[0, 0], *[[1, pc] for pc in path]],
            "observed native suffix",
        )
        require(
            c["response_opens"] == path.count(finish.OPEN) == 1, "actual open count"
        )
        require(
            c["slot0_sent_after"] == 82 + c["receipt_bytes"]
            and c["slot0_received_after"] == 88,
            "complete-frame counter projection",
        )
        expected = (
            (b"\0\0\0\x20" + hashlib.sha256(valid).digest())
            if name == "accept"
            else b""
        )
        require(
            c["receipt_wire_hex"] == expected.hex()
            and c["receipt_bytes"] == len(expected),
            "receipt projection",
        )
        codes.append("A" if name == "accept" else "R")
    eof = table["eof"]
    require(
        eof["marks"] == [0]
        and eof["watched_suffix"] == [[0, 0]]
        and eof["response_opens"] == 0
        and eof["receipt_wire_hex"] == ""
        and eof["slot0_sent_after"] == 82
        and eof["slot0_received_after"] == 87,
        "EOF projection",
    )
    return "".join(codes) + "E"


def controls(runs, table, valid):
    out = {}
    for name, change, expected in [
        (
            "wrong_last_byte_class",
            lambda r, t: r.__setitem__(valid[-1] ^ 2, r[valid[-1]]),
            "full tag last-byte predicate",
        ),
        ("dropped_decrypt_return", lambda r, t: r[0].pop(2), "observed native suffix"),
        (
            "credit_receipt_on_rejection",
            lambda r, t: t["reject"].update(
                receipt_wire_hex=t["accept"]["receipt_wire_hex"]
            ),
            "receipt projection",
        ),
        (
            "credit_open_on_eof",
            lambda r, t: t["eof"].update(response_opens=1),
            "EOF projection",
        ),
    ]:
        r, t = deepcopy(runs), deepcopy(table)
        change(r, t)
        try:
            validate(r, t, valid)
        except ValueError as e:
            require(str(e) == expected, "unrelated control failure")
        else:
            raise ValueError("accepted mutation " + name)
        out[name] = expected
    return out


def replay(args):
    parents = {}
    for name, pin in PINS.items():
        data = (ROOT / name).read_bytes()
        require(sha(data) == pin, "changed parent " + name)
        parents[name] = json.loads(data)
    blocked, packet, queued, monitor_doc, opener, caller = (parents[k] for k in PINS)
    binary = args.client.read_bytes()
    require(
        sha(binary)
        == blocked["client_sha256"]
        == packet["native_client_sha256"]
        == queued["native_client_sha256"]
        == opener["client_elf_sha256"]
        == caller["client_elf_sha256"],
        "different client",
    )
    native_tools = {
        n: sha(getattr(args, n).read_bytes()) for n in ("clang", "qemu", "lld")
    }
    require(native_tools == blocked["native_tools_sha256"], "wrong native toolchain")
    for src, expected in monitor_doc["tools_sha256"].items():
        require(
            sha((args.verus.parent / src).read_bytes()) == expected,
            "wrong Verus installation",
        )
    api = load(ROOT / VECTORS, "last_response_public_vectors")
    first, second, t1, t2, _, _ = api.public_fixture("honest", 0)
    request = ChaCha20Poly1305(t1).encrypt(bytes(12), b"\x01" + bytes(8) + b"A", b"")
    plain = b"\x02" + bytes(8) + b"\x00public"
    valid = ChaCha20Poly1305(t2).encrypt(bytes(12), plain, b"")
    require(len(valid) == 32 and len(plain) == 16, "wrong test record")

    def frame(payload):
        return len(payload).to_bytes(4, "big") + payload

    fixed = [
        [0, side, val.hex()]
        for side, val in (
            ("from client", frame(first)),
            ("to client", frame(second)),
            ("from client", frame(request)),
            ("to client", frame(valid)[:-1]),
        )
    ]
    require(
        fixed == packet["common_cut"]["transfers"][:4], "fixed public transcript/T2"
    )
    require(
        queued["native_runner_sha256"]
        == blocked["runner_sha256"]
        == packet["native_runner_sha256"],
        "archived runner",
    )
    require(
        opener["call"]
        == {
            "from_complete_frame": "0x3842d8",
            "open": "0x5137d0",
            "return": "0x3857a0",
            "receive_key_in_awaiting": 40,
            "nonce": 0,
            "ad_bytes": 0,
            "tag_bytes": 16,
            "payload_counter": 1,
            "wire_range": [26, 61466],
            "payload_range": [10, 61450],
        },
        "unexpected transport premises",
    )
    paths = {}
    for eq in (False, True):
        name = "tag_match" if eq else "tag_difference"
        paths[name] = route(binary, eq)
        require(
            paths[name] == opener["trace"]["public/" + name], "native full-tag path"
        )
    for name in ("complete", "tag_reject"):
        paths[name] = decision(binary, name)
        require(
            paths[name] == caller["native_decisions"][name], "native outer caller path"
        )
    require(
        paths["complete"]["public_calls"]
        == ["sha256(ciphertext)", "write_frame(digest,32)"]
        and paths["tag_reject"]["public_calls"] == [],
        "socket verdict contract",
    )
    profiles = {}
    sys.path[:0] = [
        str(ROOT / "proof/client-access-monitor"),
        str(ROOT / "proof/native-client-record-sites"),
    ]
    monitor = load(
        ROOT / "proof/client-access-monitor/check.py", "last_response_monitor"
    )
    with (
        tempfile.TemporaryDirectory(prefix="last-response-") as folder,
        tempfile.TemporaryDirectory(prefix="last-monitor-", dir="/tmp") as executable,
    ):
        work = Path(folder)
        compiled, _, strict = monitor.compile_checker(work, args.verus)
        exe = Path(executable) / "monitor"
        shutil.copy2(compiled, exe)
        graph = json.loads((ROOT / GRAPH).read_bytes())
        _, start, masks, pcs, edges, targets = monitor.native_graph(args.client, graph)
        certificate = monitor.serialize(start, masks, pcs, edges)
        require(
            sha(certificate.encode())
            == blocked["certificate_sha256"]
            == monitor_doc["certificate_sha256"]
            and monitor.checked_input(exe, certificate) == ["certificate accepted"]
            and strict == 28,
            "monitor certification",
        )
        guest = finish.build(args.client, work, args.clang, args.lld, sha(binary))
        guest_hash = sha(guest.read_bytes())
        watch = set(targets) | {monitor.sites.REQUEST}
        for cpu in ("max", "cortex-a53"):
            table, word = classes(cpu, monitor, exe, blocked, packet, valid)
            runs, input_hash = finish.run(
                guest, work, args.qemu, cpu, watch, t2, valid[:-1]
            )
            codes = validate(runs, table, valid)
            tests = controls(runs, table, valid)
            profile = {
                "class_rows": table,
                "verdict_codes": codes,
                "finish_executions": len(runs),
                "measured_pc_sequences_sha256": digest(runs),
                "public_guest_inputs_sha256": input_hash,
            }
            profile["expanded_rows_sha256"] = digest(
                reconstruct(profile, valid[:-1].hex())
            )
            profiles[cpu] = profile
        require(profiles["max"] == profiles["cortex-a53"], "CPU-dependent continuation")
    return dict(
        schema="native_last_response_byte_v1",
        parents_sha256=PINS,
        source_inputs_sha256={s: sha((ROOT / s).read_bytes()) for s in SOURCES},
        client_sha256=sha(binary),
        runner_sha256=guest_hash,
        archived_paired_runner_sha256=blocked["runner_sha256"],
        common_watched_word=word,
        common_watched_word_sha256=digest(word),
        common_transfers_sha256=digest(packet["common_cut"]["transfers"]),
        monitor_certificate_sha256=blocked["certificate_sha256"],
        strict_monitor_obligations=strict,
        native_tools_sha256=native_tools,
        receive_key_sha256=sha(t2),
        nonce=0,
        associated_data_bytes=0,
        response_ciphertext_prefix_hex=valid[:-1].hex(),
        accepted_last_byte=valid[-1],
        profiles=profiles,
        native_caller_paths=paths,
        hol_statement_sha256=opener["hol_statement_sha256"],
        controls=tests,
        provenance=dict(
            last_byte="public exhaustive input, followed by EOF",
            receive_operand_hex="31 published ciphertext and tag bytes plus the selected last octet; none on EOF",
            verdict="original finish branch for every octet; archived EOF",
            watched_suffix="leading slot-0 selection supplied; six freshly executed instruction PCs for every octet; archived EOF has no PCs",
            marks="compiled verified monitor on the supplied paired prefix and the corresponding watched suffix",
            response_opens="count of the measured original opener PC; zero on archived EOF",
            receipt_wire_hex="archived accepted frame checked against the native paired frame commitment; empty on other octets by the checked no-write branch and on archived EOF",
            receipt_wire_sha256="SHA-256 over the framed receipt when present",
            receipt_bytes="length of the public receipt frame, zero for absence",
            slot0_sent_after="archived for 0x54, 0x55 and EOF; otherwise derived from the checked no-write branch",
            slot0_received_after="archived for 0x54, 0x55 and EOF; otherwise derived from the supplied completed one-byte read",
        ),
        scope=dict(
            runner_entry="0x385714",
            runner_symbol="Awaiting::finish",
            fresh_finish_inputs_per_cpu=256,
            fresh_socket_runs=0,
            prior_paired_runs_per_cpu=3,
            prior_eof_per_cpu=1,
            private_memory_observed=False,
            production_probability=None,
            join="fixed public T2, same 32-byte wire body, fresh Awaiting flags, zero request ID, 61440 response maximum, valid disjoint destination and native cipher object",
            output_contract="one successful ordinary final-byte read or EOF; socket remains writable for the accepted receipt",
            measured="six original watched PCs and one opener per completed byte, including actual caller verdict; EOF from prior two-client run",
            supplied="archived paired prefix and explicit slot-0 reselection; companion schedule is not rerun",
            receipt="accepted wire from checked public transcript and paired receipt commitment; rejecting frames produce no write by native caller proof",
            counts="prior measured counts for original final byte, one-bit change and EOF; other totals derived from fixed frame length and checked caller outputs",
        ),
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for n in ("client", "qemu", "clang", "lld", "verus"):
        p.add_argument("--" + n, type=Path, required=True)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    output = json.dumps(replay(args), sort_keys=True, indent=2) + "\n"
    file = HERE / "evidence.json"
    if args.write:
        file.write_text(output)
    elif output != file.read_text():
        raise SystemExit("different frozen receipt")
    print(sha(output.encode()))


if __name__ == "__main__":
    main()
