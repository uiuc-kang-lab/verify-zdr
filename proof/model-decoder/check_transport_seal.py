#!/usr/bin/env python3
"""Check the actual outbound transport cipher wrapper and its variable-size payload copy."""

import argparse
import hashlib
import json
import struct
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT, integration
from check_encrypted_channel import run as check_service
from check_large_zero import solve
from first_max_machine import bv, decode, eq
from kv_lifetime_machine import require
from prefill_machine import declarations, rd, uf_declarations
from transport_kernel_inputs import kernel_inputs
from transport_memcpy import checked_copy
from transport_seal_state import seal_claims

MUTANTS = (
    (
        "repeat_first_ciphertext_block",
        "aead_detached_encrypt",
        0xB44BE0,
        0xAA1703E1,
        "poly_next.advances",
    ),
    (
        "truncate_partial_block",
        "aead_detached_encrypt",
        0xB44C0C,
        0x92400AA2,
        "pad_prefix.args",
    ),
    (
        "swap_authenticated_lengths",
        "aead_detached_encrypt",
        0xB44C28,
        0xA9005BF5,
        "length_block.rfc",
    ),
    (
        "misplace_final_tag",
        "aead_detached_encrypt",
        0xB44C44,
        0x91000A88,
        "finalize_tag.args",
    ),
    (
        "retain_last_cipher_state_word",
        "aead_detached_encrypt",
        0xB44C9C,
        0xB900727F,
        "detached_return.checked_wipe",
    ),
    ("wrong_small_payload_tail", "memcpy", 0xB8D24C, 0xA93F1CA6, "small_16.contents"),
    ("lose_byte_in_tiny_copies", "memcpy", 0xB8D2A4, 0x380000AA, "small_1.bounds"),
    ("misplace_large_final_pair", "memcpy", 0xB8D3A4, 0xA93E2CAA, "tail.contents"),
    ("retire_half_a_loop", "memcpy", 0xB8D370, 0xF1008042, "step_repeat.invariant"),
    (
        "copy_wrong_plaintext_count",
        "aead_noise_encrypt",
        0xB42370,
        0xAA1503E2,
        "copy_plaintext.arguments",
    ),
    (
        "repeat_key_byte_30",
        "aead_noise_encrypt",
        0xB42514,
        0x39407B09,
        "counter_zero_block.key",
    ),
    (
        "use_counter_zero_for_payload",
        "aead_noise_encrypt",
        0xB4254C,
        0x52800008,
        "detached_call.counter",
    ),
    (
        "skip_one_time_key_byte",
        "aead_noise_encrypt",
        0xB42548,
        0x381D13BF,
        "detached_call.key_erasure",
    ),
    (
        "return_plaintext_length",
        "aead_noise_encrypt",
        0xB426C4,
        0xAA1303E0,
        "tag_and_return.returned",
    ),
    (
        "write_tag_at_start",
        "aead_noise_encrypt",
        0xB426C8,
        0x3D800280,
        "tag_and_return.only_tag_store",
    ),
    (
        "skip_payload_stream_byte",
        "aead_detached_encrypt",
        0xB44BB0,
        0xD10006A2,
        "payload_stream.arguments",
    ),
)


def check(elf, solver, controls, receipts=None):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(digest in IMAGES, "unknown service ELF")
    group = ROOT / "experiments/static-sha256"
    primitive = json.loads((group / "primitive-layout.json").read_bytes())
    layouts = {
        k: primitive[k]
        for k in (
            "aead_noise_encrypt",
            "aead_detached_encrypt",
            "aead_stream_apply",
            "chacha_block",
            "chacha_apply",
            "poly_key",
            "poly_block",
            "poly_proc",
            "poly_finalize",
            "poly_final",
            "aead_stream_drop",
        )
    }
    libc = json.loads((group / "integration-layout.json").read_bytes())
    layouts.update({k: libc[k] for k in ("memcpy", "memset")})
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        image = integration.bind_code(elf, d, digest, layouts)
        raw = {
            k: (d / (k + ".bin")).read_bytes()
            for k in ("aead_noise_encrypt", "aead_detached_encrypt", "memcpy")
        }
    sigma = integration.native.elf._linked_data(image, 0x2002F0, 16, 4)
    require(sigma == b"expand 32-byte k", "wrong linked ChaCha20 constant")
    copydecl = "(set-logic QF_LIA)\n" + "".join(
        f"(declare-const {k} Int)\n" for k in ("n", "i", "b", "r")
    )

    def queries(code, is_copy):
        programs = {
            k: decode(buf, int(layouts[k]["pc"], 16)) for k, buf in code.items()
        }
        if is_copy:
            return copydecl, checked_copy(programs["memcpy"])
        names, claims = seal_claims(programs)
        header = (
            uf_declarations()
            + "(declare-fun read128 ((_ BitVec 64)) (_ BitVec 128))\n"
            + declarations(names)
        )
        header += (
            "(assert "
            + eq(rd(bv(0x2002F0), 128), bv(int.from_bytes(sigma, "little"), 128))
            + ")\n"
        )
        return header, claims

    def execute(code, is_copy, one=None):
        header, cuts = queries(code, is_copy)
        if one:
            cuts = {one: cuts[one]}
        results = solve(
            solver,
            header
            + "".join(f"(push)(assert {v})(check-sat)(pop)\n" for v in cuts.values()),
        )
        return dict(zip(cuts, results, strict=True))

    checks = execute(raw, True) | execute(raw, False)
    invalid = [
        k
        for k, v in checks.items()
        if v != ("sat" if k.endswith(".reachable") else "unsat")
    ]
    require(not invalid, "unexpected seal or memcpy results: " + str(invalid))
    mutations = []
    if controls:
        for label, k, pc, word, goal in MUTANTS:
            b = bytearray(raw[k])
            off = pc - int(layouts[k]["pc"], 16)
            require(
                struct.unpack_from("<I", b, off)[0] != word,
                "unchanged mutation " + label,
            )
            struct.pack_into("<I", b, off, word)
            observed = execute(raw | {k: bytes(b)}, k == "memcpy", goal)[goal]
            require(observed == "sat", "missing semantic counterexample " + label)
            mutations.append(label)
    service_file = HERE / "encrypted-chat-evidence.json"
    service = json.loads(service_file.read_bytes())
    incoming = check_service(elf, solver, True)
    require(
        incoming.pop("elf_sha256") == digest
        and incoming == service["same_image_static_checks"],
        "the incoming/outgoing service proof differs",
    )
    require(
        incoming["symbols"]["aead_noise_encrypt"] == layouts["aead_noise_encrypt"],
        "the checked service calls a different cipher",
    )
    return {
        "elf_sha256": digest,
        "earlier_kernel_replays": kernel_inputs(elf, digest, receipts)
        if receipts
        else {},
        "service_evidence_sha256": hashlib.sha256(
            service_file.read_bytes()
        ).hexdigest(),
        "linked_layout": layouts,
        "results": checks,
        "rejected": mutations,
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
        help="raw accepted receipts, each beside its proof directory containing kernel.log",
    )
    a = p.parse_args()
    print(json.dumps(check(a.elf, a.solver, a.controls, a.kernel_receipts), indent=2))
