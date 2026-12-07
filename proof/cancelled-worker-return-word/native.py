"""Bind one public AArch64 link value to the original response-provider memory effects."""

import hashlib
import struct

from capstone.arm64 import ARM64_OP_MEM


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def witness(code):
    from seal import PCS, cipher, explicit_store, lines, path

    seal = cipher(code)
    call = code["aead"][0x1CC]
    require(call.mnemonic == "bl" and call.operands[0].imm == PCS["final"],
            "finalizer call does not set the selected link")
    _, dominators = path(code, "aead", 0, 0x238)
    require(0x1CC in dominators, "finalizer call does not dominate the successful return")
    word = (call.address + 4).to_bytes(8, "little")

    # Entire straight-line wrapper, including every store, both incoming pointers,
    # the one call and the register restoration. Entry X30 is unchanged before STP.
    lines(code, "final", 0, [
        "sub sp, sp, #0x50", "stp x29, x30, [sp, #0x40]", "add x29, sp, #0x40",
        "ldp q0, q1, [x0]", "ldr q2, [x0, #0x20]", "ldr x9, [x0, #0x30]",
        "mov x0, sp", "str q2, [sp, #0x20]", "stp q0, q1, [sp]",
        "str x9, [sp, #0x30]", "bl #0xb451c4", "ldp x29, x30, [sp, #0x40]",
        "add sp, sp, #0x50", "ret",
    ])
    require(len(code["final"]) == 14, "unexpected finalizer length")
    store = code["final"][4]
    memory = next(arg.mem for arg in store.operands if arg.type == ARM64_OP_MEM)
    base = seal["poly_wrapper_sp"]
    first = base + memory.disp + 8  # STP stores X30 as its second 64-bit element.
    slot = set(range(first, first + 8))
    later = set()
    for off in (0x1C, 0x20, 0x24):
        later.update(explicit_store(code["final"][off], {"sp": base}))

    # The preceding AEAD instructions put the tag pointer in X8. The finalizer
    # wrapper preserves it; cipher() checks both soft leaf stores and the zero loop.
    # The outer result pointer comes from X29 - 0xc0 in Snow, with X29 = C - 0x60.
    lines(code, "aead", 0x1C0, ["add x8, x20, #1"])
    tag = -0x60 - 0xC0 + 1
    for i in code["soft"].values():
        if i.mnemonic.startswith("st"):
            later.update(explicit_store(i, {"x0": base, "x8": tag}))

    # cipher() classifies the outer normal returns and the separate ciphertext
    # destination. This includes the linked stream drop and all Snow cleanup stores.
    for lo, hi in seal["after_poly_stack_stores"]:
        later.update(range(lo, hi))
    stride = seal["snow_strided_zero"]
    later.update(stride["first"] + j * stride["step"] for j in range(stride["count"]))
    require(slot.isdisjoint(later), "a later stack store overlaps the saved word")
    require(sum(x != 0 for x in word) == 3, "different nonzero public bytes")
    return seal, first, word


def image_check(raw, parent):
    from check_writes import integration, local
    from seal import PCS, through_write

    require(raw[:6] == b"\x7fELF\x02\x01" and struct.unpack_from("<HH", raw, 16) == (2, 183),
            "expected linked little-endian AArch64 ET_EXEC")
    read = integration.native.elf._linked_data
    code = {}
    for name, row in parent["response_bodies"].items():
        address = int(row["pc"], 16)
        body = read(raw, address, row["length"], 5)
        require(address == PCS[name] and sha(body) == row["sha256"], "different provider body")
        code[name] = local(body, address)
    seal, start, word = witness(code)
    expected_seal = dict(parent["response_seal"])
    del expected_seal["generation_sp"]
    require(seal == expected_seal, "different reached seal or memory footprint")
    worker = read(raw, 0xB05CF4, 56, 5)
    write = through_write(code, local(worker, 0xB05CF4), read(raw, 0xBAE4F8, 56, 6))
    require(dict(write, worker_slice_sha256=sha(worker)) == parent["response_write_entry"],
            "different service return or linked response write")

    # Negative control: the first operand still contains the same frame pointer,
    # but storing XZR instead of X30 no longer supplies the public nonzero witness.
    original = code["final"][4]
    changed = (int.from_bytes(original.bytes, "little") | (31 << 10)).to_bytes(4, "little")
    mutated = dict(code, final={**code["final"], 4: local(changed, original.address)[0]})
    try:
        witness(mutated)
    except ValueError as err:
        require("unexpected instruction at 0x4" in str(err), "unexpected save control diagnostic")
    else:
        raise ValueError("lost link value accepted")

    # A store in place of the finalizer's first source load is invisible to the
    # parent's credited-store lower bound but invalidates the new last-value proof.
    overwrite = (0xF90027FF).to_bytes(4, "little")  # STR XZR,[SP,#72].
    original = code["final"][0xC]
    mutated = dict(code, final={**code["final"], 0xC: local(overwrite, original.address)[0]})
    try:
        witness(mutated)
    except ValueError as err:
        require("unexpected instruction at 0xc" in str(err), "unexpected late-store diagnostic")
    else:
        raise ValueError("later overwrite accepted")
    return start, word, write["serve_frame_bytes"]
