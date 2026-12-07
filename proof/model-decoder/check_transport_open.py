#!/usr/bin/env python3
"""Bind the service's receive wrapper, arbitrary-length memcpy, and native MAC and stream proofs."""

import argparse
import hashlib
import json
import re
import struct
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT, integration
from check_encrypted_channel import run as check_channel
from check_large_zero import solve
from check_snow_transport_open import EXPORTS, VALUES
from first_max_machine import bv, decode, eq
from kv_lifetime_machine import require
from prefill_machine import declarations, rd, uf_declarations
from transport_kernel_inputs import kernel_inputs
from transport_memcpy import checked_copy
from transport_open_state import open_claims

# Each instruction change targets a value or write that remains live.
MUTATIONS = (
    ("copy_wire_including_tag", 0xB41EF4, 0xAA0503E2, "copy.arguments"),
    ("drop_final_key_byte", 0xB420A4, 0x39407B29, "counter_zero.key"),
    ("select_neighbor_nonce", 0xB420A8, 0xF80F4379, "counter_zero.nonce"),
    ("use_counter_zero_for_payload", 0xB420E0, 0x52800008, "detached.nonce"),
    ("authenticate_from_wire_start", 0xB420F0, 0xAA1703E5, "detached.args"),
    (
        "skip_last_key_spill_on_failure",
        0xB4224C,
        0x390023FF,
        "mismatch.key_spill_erasure",
    ),
    ("return_incorrect_reject_detail", 0xB421C4, 0x528000A8, "mismatch.result"),
    ("return_original_wire_pointer", 0xB422D8, 0xF9000677, "success.result"),
)


def open_statements(kernel_log):
    statements = integration.native.validate_log(
        kernel_log.read_text(), EXPORTS + VALUES
    )
    for name, statement in statements.items():
        require(
            statement.count("ensures arm") == (1 if name in EXPORTS else 0),
            "wrong number of native judgments in " + name,
        )
    return {
        "kernel_log_sha256": hashlib.sha256(kernel_log.read_bytes()).hexdigest(),
        "statements_sha256": {
            name: hashlib.sha256(text.encode()).hexdigest()
            for name, text in statements.items()
        },
    }


def key_derivation(path, layout, sigma):
    name = "CANDIDATE_SNOW_DECRYPT_KEY_DERIVATION"
    summary = json.loads(
        (ROOT / "experiments/static-sha256/noise-handshake-evidence.json").read_bytes()
    )
    raw = path.read_bytes()
    hol = json.loads(raw)
    digest = hashlib.sha256(raw).hexdigest()
    require(
        digest == summary["receipt_sha256"]
        and hol["passed"]
        and hol["elf_sha256"] == IMAGES[0],
        "unexpected Snow key derivation receipt",
    )
    statement = hol["theorems"][name]
    fingerprint = hashlib.sha256(statement.encode()).hexdigest()
    transcript = hol["logs"]["kernel.log"]
    require(
        fingerprint == summary["all_statements_sha256"][name]
        and transcript == summary["kernel_log_sha256"]
        and any(
            hashlib.sha256(p.read_bytes()).hexdigest() == transcript
            for p in path.parent.glob("*/kernel.log")
        ),
        "key derivation statement or transcript differs",
    )
    code = (
        "aead_noise_decrypt",
        "aead_stream_apply",
        "chacha_apply",
        "chacha_block",
        "poly_key",
    )
    addresses = {
        int(a) for a in re.findall(r"aligned_bytes_loaded s \(word (\d+)\)", statement)
    }
    require(
        addresses == {int(layout[k]["pc"], 16) for k in code}
        and all(layout[k] == hol["layout"][k] for k in code),
        "different Snow key derivation instructions",
    )
    require(
        hol["linked_constants"]["chacha_constant"]
        == {
            "address": "0x2002f0",
            "bytes": 16,
            "sha256": hashlib.sha256(sigma).hexdigest(),
            "relro": False,
        },
        "wrong linked Snow constant",
    )
    return {
        "receipt_sha256": digest,
        "kernel_log_sha256": transcript,
        "theorem": name,
        "statement_sha256": fingerprint,
        "linked_symbols": list(code),
        "linked_constant": "chacha_constant",
    }


def run(elf, solver, controls, receipts=None, kernel_log=None, key_receipt=None):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(digest in IMAGES, "unknown service ELF")
    group = ROOT / "experiments/static-sha256"
    inputs = json.loads((group / "primitive-layout.json").read_bytes())
    layout = {
        key: inputs[key]
        for key in (
            "aead_noise_decrypt",
            "aead_detached_decrypt",
            "aead_stream_apply",
            "aead_stream_drop",
            "chacha_apply",
            "chacha_block",
            "poly_key",
            "poly_block",
            "poly_proc",
            "poly_finalize",
            "poly_final",
            "dalek_black_box",
            "aead_detached_encrypt",
        )
    }
    libc = json.loads((group / "integration-layout.json").read_bytes())
    layout.update({key: libc[key] for key in ("memset", "memcpy")})
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        image = integration.bind_code(elf, work, digest, layout)
        raw = (work / "aead_noise_decrypt.bin").read_bytes()
        memcpy = (work / "memcpy.bin").read_bytes()
    sigma = integration.native.elf._linked_data(image, 0x2002F0, 16, 4)
    require(sigma == b"expand 32-byte k", "wrong linked ChaCha constant")

    def execute(header, facts):
        result = solve(
            solver,
            header
            + "".join(f"(push)(assert {q})(check-sat)(pop)\n" for q in facts.values()),
        )
        return dict(zip(facts, result, strict=True))

    pc = int(layout["aead_noise_decrypt"]["pc"], 16)

    def wrapper(code, only=None):
        names, facts = open_claims(decode(code, pc))
        header = (
            uf_declarations()
            + "(declare-fun read128 ((_ BitVec 64)) (_ BitVec 128))\n"
            + declarations(names)
            + "(assert "
            + eq(rd(bv(0x2002F0), 128), bv(int.from_bytes(sigma, "little"), 128))
            + ")\n"
        )
        return execute(header, {only: facts[only]} if only else facts)

    copies = checked_copy(decode(memcpy, int(layout["memcpy"]["pc"], 16)))
    copy_header = "(set-logic QF_LIA)\n" + "".join(
        f"(declare-const {k} Int)\n" for k in ("n", "i", "b", "r")
    )
    results = {
        "memcpy." + k: v for k, v in execute(copy_header, copies).items()
    } | wrapper(raw)
    require(
        all(
            v == ("sat" if k.endswith(".reachable") else "unsat")
            for k, v in results.items()
        ),
        "wrong Snow or memcpy symbolic transition",
    )
    rejected = []
    if controls:
        for label, address, word, goal in MUTATIONS:
            mutated = bytearray(raw)
            require(
                struct.unpack_from("<I", mutated, address - pc)[0] != word,
                "unchanged instruction " + label,
            )
            struct.pack_into("<I", mutated, address - pc, word)
            require(
                wrapper(bytes(mutated), goal)[goal] == "sat",
                "missing counterexample " + label,
            )
            rejected.append(label)
    previous_path = HERE / "encrypted-chat-evidence.json"
    previous = json.loads(previous_path.read_bytes())
    channel = check_channel(elf, solver, True)
    require(
        channel.pop("elf_sha256") == digest
        and channel == previous["same_image_static_checks"]
        and channel["symbols"]["aead_noise_decrypt"] == layout["aead_noise_decrypt"],
        "service receive path or cipher object differs from the accepted record",
    )
    return {
        "elf_sha256": digest,
        "symbols": layout,
        "service_evidence_sha256": hashlib.sha256(
            previous_path.read_bytes()
        ).hexdigest(),
        "earlier_kernel_replays": kernel_inputs(elf, digest, receipts)
        if receipts
        else {},
        "results": results,
        "rejected": rejected,
        "snow_open_kernel": open_statements(kernel_log) if kernel_log else {},
        "snow_key_derivation": key_derivation(key_receipt, layout, sigma)
        if key_receipt
        else {},
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--solver", default="z3")
    p.add_argument("--controls", action="store_true")
    p.add_argument(
        "--kernel-receipts",
        type=Path,
        nargs=3,
        metavar=("STREAM", "PRIMITIVES", "AUTH"),
    )
    p.add_argument(
        "--open-kernel-log",
        type=Path,
        help="kernel transcript from the Snow open prover",
    )
    p.add_argument(
        "--key-derivation-receipt",
        type=Path,
        help="original native handshake proof containing Snow block-zero key derivation",
    )
    a = p.parse_args()
    print(
        json.dumps(
            run(
                a.elf,
                a.solver,
                a.controls,
                a.kernel_receipts,
                a.open_kernel_log,
                a.key_derivation_receipt,
            ),
            indent=2,
        )
    )
