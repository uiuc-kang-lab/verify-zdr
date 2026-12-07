"""Architectural instructions in canonical record preparation outside libc bodies."""
import re
import struct
from pathlib import Path

from check_bpe_workspace import instruction_count
from check_record_normalization import frame_layout


def caller_count(body, guards, *, take_last=()):
    # Charge the call instruction here. The caller of this function supplies
    # each callee's body cost with the audited invocation multiplicity.
    code = {
        pc: (end, "call 0" if op.startswith("call ") else op)
        for pc, (end, op) in body.items()
    }
    return instruction_count(code, guards, {0: 0}, take_last=take_last)


def recognition(kernel):
    window = kernel("11fixed_added6window")
    added = kernel("11fixed_added8added_at")
    matches = kernel("11fixed_added7matches")
    fill = kernel("15added_positions4fill")
    build = kernel("16segment_schedule5build")
    guards = {0xe: (0, 1)}
    previous = None
    for pc, (_, op) in window.items():
        offset = pc - min(window)
        if 0x426 <= offset < 0x736 and op.startswith(("ja ", "je ")):
            limit = int(re.fullmatch(r"cmp \$(0x[0-9a-f]+),%rax", previous)[1], 16)
            if op.startswith("ja "):
                taken = sum(index > limit for index in range(0, 262, 2))
            else:
                assert limit == 262
                taken = 1
            guards[offset] = taken, 131
        previous = op
    assert len(guards) == 22
    shifted = caller_count(window, guards, take_last=tuple(guards))

    # check_added_kernels binds these same 26 literal extents to the ELF.
    offsets_file = Path(__file__).resolve().parents[2] / "models/tokenizer/offsets.bin"
    offsets = struct.unpack("<27I", offsets_file.read_bytes()[-27 * 4:])
    literal_total = 0
    for start, end in zip(offsets, offsets[1:]):
        length = end - start
        assert 4 <= length < 32 and end < 0xee5b6
        groups, tail = divmod(length, 4)
        literal_total += caller_count(matches, {
            0xd: (1, 1), 0x16: (1, 1), 0x26: (0, 1),
            0x242: (groups - 1, groups), 0x26d: (tail, tail + 1),
        })
    scan = caller_count(added, {0x97: (1, 26), 0xb4: (26, 26)}, take_last=(0x97,))
    fill_caller = caller_count(fill, {0x33: (0, 261), 0x7f: (260, 261)})
    return fill_caller + 261 * (shifted + scan + literal_total), caller_count(build, {0x5d: (260, 261)})


def tokenizer_instructions(kernel, read, select, *, libc_calls, record, formatter, ordering, composition,
                           emission, emitter, placement, category, packing, reduction, serializer):
    added, schedule = recognition(kernel)
    assert (added, schedule) == (5_850_338, 4_181)
    # The record normalizer supplies a valid formatted view even on refusal.
    dispatch = len(frame_layout(read, set())) + len(frame_layout(select, {0x51c}))
    subtotal = sum((record, formatter, dispatch, ordering, composition, emission, emitter,
                165 * placement, category, added, schedule, packing, reduction, serializer))
    game = Path(__file__).with_name("instruction_count_game.rs").read_text()
    constant, = re.findall(r"pub const TOKENIZER_NONLIBC:u64=([0-9_]+);", game)
    calls, = re.findall(r"pub const TOKENIZER_LIBC_CALLS:u64=([0-9_]+);", game)
    assert libc_calls == int(calls)
    assert subtotal == int(constant)
    return subtotal
