#!/usr/bin/env python3
"""Bind the original responder's constructor, Start result and first request key to one worker."""

import argparse
import hashlib
import json
import shutil
import struct
import sys
import tempfile
from pathlib import Path

import capstone
import check_finished_channel as finish
import cryptography
import responder_owner_machine as owner
from check_decoder import HERE, ROOT, integration
from check_encrypted_channel import OPEN_LAYOUT
from check_responder_initial_vectors import check_literals
from kv_lifetime_machine import decoded, require
from responder_owner_vectors import STATIC
from responder_owner_vectors import run as paired


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


# Compare intended assertions only after replacing genuine instructions in the
# decoded post-binding test copy. Never execute a modified release binary.
CONTROLS = (
    (
        "wrong_ready_stage",
        0xB0828C,
        "88008052",
        "68008052",
        "constructor stage or success",
    ),
    (
        "wrong_provider_low_half",
        0xB082B4,
        "600600ad",
        "610600ad",
        "constructor provider bytes",
    ),
    (
        "truncated_constructor_move",
        0xB0E75C,
        "02338052",
        "02328052",
        "server::start substituted constructor context",
    ),
    (
        "different_attestation_provider",
        0xB0E770,
        "a00240f9",
        "a00a40f9",
        "attestation object",
    ),
    (
        "truncated_worker_store",
        0xB059B8,
        "024f8052",
        "024e8052",
        "worker retained incomplete start result",
    ),
    (
        "truncated_worker_resume",
        0xB05BF8,
        "024f8052",
        "02088052",
        "worker resumed different Started",
    ),
    (
        "wrong_flight_socket",
        0xB05A70,
        "e19f40f9",
        "e1a340f9",
        "frame uses wrong worker borrow",
    ),
    ("role_swapped", 0xB08B38, "e3031f2a", "23008052", "incorrect split role"),
    ("wrong_channel_provider", 0xB08B58, "e8c340f9", "e8bf40f9", "installed provider"),
    (
        "send_slot_instead_of_receive",
        0xB0800C,
        "c1820091",
        "c1020091",
        "non-receive key install",
    ),
    (
        "second_receive_counter",
        0xB0802C,
        "e1031faa",
        "210080d2",
        "wrong transport arguments",
    ),
)


def controls(code):
    results = {}
    for name, pc, before, after, wanted in CONTROLS:
        require(code[pc].bytes.hex() == before, "control original " + name)
        changed = {**code, **decoded(bytes.fromhex(after), pc)}
        try:
            owner.run(changed, 329, 40)
        except ValueError as err:
            require(str(err) == wanted, f"{name}: {err}; expected {wanted}")
            results[name] = wanted
        else:
            raise ValueError("undetected mutation " + name)
    return results


def bind(elf, tmp):
    expected = integration.prepare_reset.RECORDED
    require(sha(elf.read_bytes()) == expected, "unknown original service")
    digest, code = finish.bind(elf, tmp)
    layout = read(HERE / "responder-owner-layout.json")
    layout.update(read(STATIC / "responder-initial-layout.json"))
    layout["serve"] = read(HERE / "chat-input-layout.json")["serve"]
    layout["channel"] = OPEN_LAYOUT
    layout["cipher_set"] = read(STATIC / "primitive-layout.json")["cipher_set"]
    extra = tmp / "extra"
    extra.mkdir()
    image = integration.bind_code(elf, extra, digest, layout)
    check_literals(image, layout["build_responder"])
    table = integration.native.elf._linked_data(
        image, owner.CIPHER_TABLE, 64, 6, relro=True
    )
    require(
        struct.unpack("<8Q", table)[4:7] == (owner.CIPHER_SET, 0xB42330, owner.DECRYPT),
        "wrong installed cipher method slots",
    )
    for name, row in layout.items():
        code.update(decoded((extra / (name + ".bin")).read_bytes(), int(row["pc"], 16)))
    return code, sha(table)


def run(elf, client, clang, lld, qemu):
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        code, table = bind(elf, work)
        trace = owner.run(
            code,
            owner.Extents(tuple(range(1, 16385))),
            owner.Extents(tuple(range(25, 16418))),
        )
        checks = controls(code)
        vectors = paired(elf, client, work, clang, lld, qemu)
    reference = {}
    for name, statements in (
        (
            "native-responder-constructor",
            ("CANDIDATE_RESPONDER_VERIFIED_INITIAL_STATE",),
        ),
        (
            "native-honest-handshake",
            (
                "CANDIDATE_NOISE_WRITER_VERIFIED_RETURN",
                "CANDIDATE_NOISE_READER_VERIFIED_RETURN",
                "CANDIDATE_NOISE_HONEST_HANDSHAKE",
                "DALEK_HONEST_SHARED",
            ),
        ),
        ("client-standard-writer", ("CLIENT_WRITER_STANDARD_RETURN",)),
    ):
        record = read(STATIC / (name + "-evidence.json"))
        require(
            record["elf_sha256"]
            == (
                sha(client.read_bytes()) if "client" in name else sha(elf.read_bytes())
            ),
            "prior theorem measured a different ELF",
        )
        reference.update({k: record["statement_sha256"][k] for k in statements})
    reference["CANDIDATE_NOISE_SPLIT_NATIVE"] = read(
        STATIC / "integration-evidence.json"
    )["accepted_replay"]["all_statements_sha256"]["CANDIDATE_NOISE_SPLIT_NATIVE"]
    inputs = {
        Path(mod.__file__).resolve()
        for mod in tuple(sys.modules.values())
        if getattr(mod, "__file__", None)
        and Path(mod.__file__).resolve().is_relative_to(ROOT)
        and Path(mod.__file__).suffix == ".py"
    }
    inputs.update(
        HERE / n
        for n in (
            "responder-owner-layout.json",
            "responder-owner-client-layout.json",
            "responder_owner_client.S",
            "responder_owner_service.S",
            "finished-channel-layout.json",
            "finished-channel-evidence.json",
            "accepted-request-evidence.json",
            "chat-input-layout.json",
        )
    )
    inputs.update(
        STATIC / n
        for n in (
            "client_initiate_record_vectors.S",
            "native-honest-handshake-evidence.json",
            "native-responder-constructor-evidence.json",
            "client-standard-writer-evidence.json",
            "integration-evidence.json",
            "client-writer-layout.json",
            "responder-initial-layout.json",
            "primitive-layout.json",
        )
    )
    from check_client_writer_vectors import client as client_checks

    inputs.update(client_checks.LAYOUTS)
    h = finish.handshake
    inputs.update(
        (
            integration.LAYOUT,
            h.primitives.LAYOUT,
            h.writer.boundaries.DH_LAYOUT,
            h.writer.public.LAYOUT,
            h.scalar.edwards.LAYOUT,
        )
    )
    peer_trace = next(
        x
        for x in read(HERE / "accepted-request-evidence.json")["images"]
        if x["elf_sha256"] == sha(elf.read_bytes())
    )
    require(
        peer_trace["machine"]["obligations"]["channel_opens_completed_frame.effect"]
        == "unsat",
        "first application handoff missing",
    )
    return {
        "service_elf": sha(elf.read_bytes()),
        "scope": "original responder owner through first application Snow call; selected client second flight exercised in QEMU",
        "ranges": {
            "evidence_inclusive": [1, 16384],
            "request_wire_inclusive": [25, 16417],
        },
        "trace": trace,
        "mutation_diagnostics": checks,
        "upstream_statements": reference,
        "cipher_table_sha256": table,
        "cross_image": vectors,
        "sources": {
            str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in sorted(inputs)
        },
        "tool_versions": {
            "capstone": capstone.__version__,
            "cryptography": cryptography.__version__,
        },
        "tool_sha256": {
            key: sha(Path(shutil.which(tool)).read_bytes())
            for key, tool in [("qemu", qemu), ("clang", clang), ("lld", lld)]
        },
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service", type=Path)
    parser.add_argument("client", type=Path)
    for name, default in [
        ("clang", "clang"),
        ("lld", "ld.lld"),
        ("qemu", "qemu-aarch64"),
    ]:
        parser.add_argument("--" + name, default=default)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = (
        json.dumps(
            run(args.service, args.client, args.clang, args.lld, args.qemu), indent=2
        )
        + "\n"
    )
    if args.output:
        args.output.write_text(report)
    else:
        print(report, end="")
