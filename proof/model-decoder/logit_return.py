"""Lift the linked eight-lane logit canonicalization loop and its caller return."""

import struct
from collections import Counter
from dataclasses import dataclass

from check_norm_call import VOCAB
from norm_call_path import STEP, Address, Trace
from transition import signed

START = 0xB3F41C
GROUP = 0xB3F444
ADVANCE = 0xB3F438
EPILOGUE = 0xB3F318
RET = 0xB3F338
NAN = 0x7FC00000
INF = 0x7F800000
MAG = 0x7FFFFFFF


def require(ok, why):
    if not ok:
        raise ValueError(why)


def read_word(code, pc):
    return struct.unpack_from("<I", code, pc - STEP)[0]


@dataclass(frozen=True)
class Lane:
    index: int
    mask: int = 0xFFFFFFFF


def group(code, mask, threshold, replacement):
    """A Lane represents all 32-bit inputs in the chosen NaN/non-NaN class."""
    original = [Lane(i) for i in range(8)]
    memory = original.copy()
    loaded, stores, pcs = [], [], []
    pred = None
    pc = GROUP
    while pc != ADVANCE:
        require(
            GROUP <= pc <= 0xB3F534 and pc not in pcs, "unexpected logit control flow"
        )
        pcs.append(pc)
        ins = read_word(code, pc)
        nxt = pc + 4
        if ins in (0x3CDF0100, 0x3DC00100):  # LDUR Q0,[X8,#-16] / LDR Q0,[X8]
            base = 0 if ins == 0x3CDF0100 else 4
            loaded = memory[base : base + 4]
            require(
                all(isinstance(x, Lane) for x in loaded), "overwrote a future input"
            )
        elif ins == 0x6F047400:  # BIC V0.4S,#128,LSL #24
            require(len(loaded) == 4, "uninitialized mask operand")
            loaded = [Lane(x.index, x.mask & ~(128 << 24)) for x in loaded]
        elif (
            ins == 0xD503201F
        ):  # NOP; removing BIC exposes the sign bit to the comparison.
            pass
        elif ins == 0x1E26000B:  # FMOV W11,S0
            current = loaded[0]
        elif ins & 0xFFE0FFFF == 0x0E003C0B:  # UMOV W11,V0.S[lane]
            imm = (ins >> 16) & 31
            require(imm & 7 == 4, "wrong vector element width")
            current = loaded[imm >> 3]
        elif ins == 0x6B09017F:  # CMP W11,W9
            require(
                current.mask == MAG and threshold == INF, "different source NaN test"
            )
            pred = bool(mask & (1 << current.index))
        elif ins & 0xFF000010 == 0x54000000:  # B.HI or B.LS, unsigned comparison
            cc = ins & 15
            require(cc in (8, 9) and pred is not None, "different condition code")
            if pred == (cc == 8):
                nxt = pc + 4 * signed((ins >> 5) & 0x7FFFF, 19)
        elif ins & 0xFFE00FFF == 0xB800010A or ins & 0xFFC003FF == 0xB900010A:
            offset = (
                signed((ins >> 12) & 511, 9)
                if ins >> 24 == 0xB8
                else 4 * ((ins >> 10) & 4095)
            )
            require(
                -16 <= offset <= 12 and offset % 4 == 0, "store outside current logits"
            )
            i = (16 + offset) // 4
            memory[i] = replacement
            stores.append(i)
        elif ins >> 26 == 0x05:
            nxt = pc + 4 * signed(ins & 0x3FFFFFF, 26)
        else:
            raise ValueError(
                f"unsupported canonicalization instruction {pc:#x} {ins:#010x}"
            )
        pc = nxt
    expected = [NAN if mask & (1 << i) else word for i, word in enumerate(original)]
    require(memory == expected, "wrong public output word")
    require(
        stores == [i for i in range(8) if mask & (1 << i)], "incorrect store footprint"
    )
    return pcs


def replay(code):
    t = Trace()
    t.sp, t.pc, t.regs[20] = Address("stack"), START, Address("logits")
    t.execute(code, [], {GROUP})
    threshold, replacement = t.regs[9], t.regs[10]
    require(
        t.regs[8] == Address("logits", 16) and t.regs[12] == VOCAB,
        "wrong buffer or count",
    )
    require(
        t.regs[0] == 255 and not t.stores and not t.reads,
        "incorrect success tag or setup frame",
    )
    counts = Counter()
    for mask in range(256):
        counts.update(group(code, mask, threshold, replacement))
    require(
        set(counts) == set(range(GROUP, 0xB3F538, 4)),
        "unaccounted canonicalization instruction",
    )
    require(read_word(code, ADVANCE) == 0xF100218C, "wrong eight-word countdown")
    require(read_word(code, ADVANCE + 4) == 0x91008108, "wrong 32-byte advance")
    branch = read_word(code, ADVANCE + 8)
    require(
        branch & 0xFF00001F == 0x54000000
        and ADVANCE + 8 + 4 * signed((branch >> 5) & 0x7FFFF, 19) == EPILOGUE
        and ADVANCE + 12 == GROUP,
        "wrong exit or loop target",
    )
    # Replay the real entry spills so the terminal postcondition uses its caller's values.
    entry = Trace()
    entry.execute(code, [True, False, False, False, True, False], {0xB3A488})
    require(
        entry.sp == Address("stack")
        and entry.slots[Address("stack", 16)] == Address("logits"),
        "wrong saved output pointer",
    )
    t.slots = entry.slots.copy()
    for i in range(19, 31):
        t.regs[i] = f"clobber_{i}"
    t.pc = EPILOGUE
    t.reads.clear()
    t.execute(code, [], {RET})
    require(read_word(code, RET) == 0xD65F03C0, "wrong return register")
    require(
        t.sp == Address("stack", 8576)
        and t.regs[19:31] == [f"x{i}" for i in range(19, 31)]
        and t.regs[0] == 255
        and not t.stores,
        "incorrect restored caller",
    )
    require(
        sorted(a.offset for a in t.reads) == list(range(8480, 8576, 8)),
        "wrong epilogue frame",
    )
    return {
        "class_masks": 256,
        "instructions_in_group": len(counts),
        "groups": VOCAB // 8,
        "words": VOCAB,
        "restored_registers": list(range(19, 31)),
        "return_pc": hex(RET),
    }
