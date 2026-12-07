"""Track the cleared 512-byte head allocation through the last decoder return."""

from types import FunctionType

from check_writes import expect, local, require

# isort: split
from capstone.arm64 import ARM64_OP_MEM
from kv_lifetime_machine import register, width
from step_caller import Caller, replay
from transition import Address


def frame_register(i, reg):
    return any(
        i.reg_name(x) in (("fp", "x29") if reg == "fp" else (reg,))
        for x in i.regs_access()[1]
    )


def span_sets(xs):
    intervals = []
    for n in sorted(set(xs)):
        if intervals and intervals[-1][1] == n:
            intervals[-1][1] = n + 1
        else:
            intervals.append([n, n + 1])
    return intervals


def last_caller(raw, e, article):
    step = int(e["model_step"]["pc"], 16)
    calls = []
    active = False

    class Observed(Caller):
        def abi_return(self, pc):
            nonlocal active
            if pc == step + 0x4BC and self.value("x22") == 27:
                require(
                    self.value("sp") == Address("stack"),
                    "active decoder frame mismatch",
                )
                active = True
            elif active:
                calls.append(pc - step)
            super().abi_return(pc)

        def write(self, p, n, v):
            if active and p.region == "stack":
                require(p.offset >= 0, "decoder writes its retired child frame")
            super().write(p, n, v)

    run = FunctionType(
        replay.__code__, {**replay.__globals__, "Caller": Observed}, replay.__name__
    )
    require(
        run(raw["model_step"], e, article)["layers"] == 28, "last layer unreachable"
    )
    sequence = {
        0x4FC: "publish",
        0x570: "attention",
        0x598: "matvec",
        0x6B0: "norm",
        0x704: "matvec",
        0x72C: "matvec",
        0x740: "silu",
        0x768: "matvec",
        0x8C8: "norm",
        0x93C: "matvec",
    }
    require(calls == list(sequence), "incorrect post-wipe callees")
    return sequence


def footprint(raw, e):
    # Coordinates here are relative to the decoder's active SP. Verify the
    # code which creates each frame. Published leaf write sets account for
    # all non-stack aliases, including the linked separated outputs.
    frames = {
        "publish": 16,
        "attention": 288,
        "norm": 64,
        "matvec": 16,
        "silu": 80,
        "sqrtf": 0,
    }
    for n, size in frames.items():
        ins = local(raw[n], int(e[n]["pc"], 16))
        for k, i in ins.items():
            if not frame_register(i, "sp"):
                continue
            require(
                (i.mnemonic == "sub" and i.op_str == f"sp, sp, #{hex(size)}")
                or (i.mnemonic == "add" and i.op_str == f"sp, sp, #{hex(size)}")
                or (i.mnemonic == "stp" and i.op_str.endswith(f"[sp, #-{hex(size)}]!"))
                or (i.mnemonic == "ldp" and i.op_str.endswith(f"[sp], #{hex(size)}")),
                f"unaccounted SP update in {n} at {k:#x}",
            )
        if size:
            require(
                frame_register(ins[0], "sp")
                and sum(
                    frame_register(i, "sp") and i.mnemonic in ("sub", "stp")
                    for i in ins.values()
                )
                == 1,
                "reentrant frame allocation",
            )
    pc = int(e["attention"]["pc"], 16)
    ins = local(raw["attention"], pc)
    expect(ins, 0x2C, "add x29, sp, #0xc0")
    require(
        {k for k, i in ins.items() if frame_register(i, "fp")} == {0x2C, 0x850},
        "different attention frame pointer",
    )
    stores = {}
    for k, i in ins.items():
        if not i.mnemonic.startswith("st"):
            continue
        m = next(a for a in i.operands if a.type == ARM64_OP_MEM)
        name = i.reg_name(m.mem.base)
        if name not in ("fp", "x29", "sp"):
            continue
        require(
            not m.mem.index and not i.writeback, "dynamic attention stack destination"
        )
        start = m.mem.disp + (192 if name != "sp" else 0)
        n = width(register(i, i.operands[0])) * (2 if i.mnemonic == "stp" else 1)
        require(0 <= start < start + n <= 288, "out-of-frame store")
        stores[k] = (start, n)
    # The first 16 paths of the successful numerical attention proof have
    # nonempty heads. These stores all precede the first floating-point loop.
    conditional = {
        k
        for k in range(0, 0x15C, 4)
        if ins[k].mnemonic.startswith("b.")
        or ins[k].mnemonic in ("cbz", "cbnz", "tbnz", "tbz", "b", "bl")
    }
    require(
        conditional == {0x38, 0x4C, 0x5C, 0x150}, "unexpected attention prefix branches"
    )
    for k, v in {
        0x38: f"b.hi #{hex(pc + 0x774)}",
        0x4C: f"b.hs #{hex(pc + 0x730)}",
        0x5C: f"tbz w8, #0, #{hex(pc + 0x748)}",
        0x150: f"b.eq #{hex(pc + 0x7F8)}",
        0x6C: "lsr x28, x10, #7",
        0x78: "mov x23, xzr",
        0x7C: "mov x6, xzr",
        0x14C: "cmp x6, x28",
    }.items():
        expect(ins, k, v)
    # Normal-path prerequisites from the decoder call are pos+1 <= 2048,
    # layer 27 < 28, active flag=1 and ninth argument=2048, so all four
    # branches fall through. The ELF saves three pairs of D registers in
    # the upper end of the former normalized-head interval.
    for k, reg, addr in [(4, 15, 128), (8, 13, 144), (12, 11, 160)]:
        expect(ins, k, f"stp d{reg}, d{reg - 1}, [sp, #{hex(addr)}]")
    # Distinct, guaranteed nonzero constants at return. No further write
    # intersects these bytes, even in the conservative all-site footprint.
    for k, v in {
        0xB8: "mov w8, #0xaa3b",
        0xBC: "movk w8, #0x3fb8, lsl #16",
        0xC8: "str w8, [sp, #0x2c]",
        0xCC: "mov w8, #0x7200",
        0xD4: "movk w8, #0xbf31, lsl #16",
        0xE0: "str w8, [sp, #0x28]",
    }.items():
        expect(ins, k, v)
    for start, end in [(0xBC, 0xC8), (0xD4, 0xE0)]:
        require(
            not any(
                frame_register(ins[k], "w8") or frame_register(ins[k], "x8")
                for k in range(start + 4, end, 4)
            ),
            "changed constant reaching store",
        )
    require(
        {k for k, (a, n) in stores.items() if a < 48 and a + n > 40} == {0xC8, 0xE0},
        "later write to attention constants",
    )
    require(
        all(not (a < 176 and 128 < a + n) for k, (a, n) in stores.items() if k > 12),
        "later write to saved SIMD words",
    )
    target = range(-624, -112)

    def touched(items):
        return {
            v + 624
            for start, n in items
            for v in range(start - 288, start - 288 + n)
            if v in target
        }

    possible = touched(stores.values())
    must = touched(v for k, v in stores.items() if k <= 0x158)
    require(must == possible, "unproved path-sensitive attention extent")
    zeros = span_sets(set(range(512)) - possible)
    reused = span_sets(possible)
    require(
        zeros == [[0, 336], [456, 464]] and reused == [[336, 456], [464, 512]],
        "different physical scratch partition",
    )
    return {
        "guaranteed_zero_byte_intervals": zeros,
        "definitely_rewritten_byte_intervals": reused,
        "zero_bytes": 512 - len(must),
        "rewritten_bytes": len(must),
        "saved_incoming_attention_simd_bytes": [464, 512],
        "little_endian_words": {"376": "bf317200", "380": "3fb8aa3b"},
        "descendant_frame_bytes": frames,
    }


def changes(raw, e, article, mutate, reject):
    m = raw["attention"]

    def go(k, bit):
        return footprint({**raw, "attention": mutate(m, k, bit=bit)}, e)

    return {
        "change_reused_constant": reject(
            lambda: go(0xCC, 1 << 5), "unexpected instruction"
        ),
        "redirect_simd_save": reject(lambda: go(8, 1 << 15), "unexpected instruction"),
        "skip_the_last_wiped_head": reject(
            lambda: last_caller(
                {**raw, "model_step": mutate(raw["model_step"], 0x4BC, bit=1)},
                e,
                article,
            ),
            "incorrect linked head",
        ),
    }


def saved_simd(raw, e):
    """Bind the attention spill to the original *decoder-entry* low SIMD words."""
    import re

    names = (
        "model_step",
        "embedding",
        "matvec",
        "head",
        "publish",
        "attention",
        "silu",
        "norm",
        "sqrtf",
        "memset",
    )
    special = {
        "attention": (288, 192, 128, 4, 0x858, 0x868),
        "silu": (80, 64, 0, 0, 0x3E8, 0x3F4),
    }
    result = {}
    for name in names:
        pc = int(e[name]["pc"], 16)
        ins = local(raw[name], pc)
        modified = {
            k
            for k, i in ins.items()
            if any(
                re.fullmatch(r"[qvbhsd]1[0-5]", i.reg_name(n))
                for n in i.regs_access()[1]
            )
        }
        if name not in special:
            require(not modified, f"unexpected nonvolatile SIMD write in {name}")
            result[name] = "never writes D10 through D15"
            continue
        size, frame, base, first, last, ret = special[name]
        require(
            {k for k, i in ins.items() if i.mnemonic == "ret"} == {ret},
            "alternate SIMD return",
        )
        require(
            all(k >= first + 12 for k in modified), "SIMD bank changes before spill"
        )
        stores = set()
        for k, i in ins.items():
            if not i.mnemonic.startswith("st"):
                continue
            mi = 2 if i.mnemonic == "stp" else 1
            addr = i.operands[mi].mem
            rn = i.reg_name(addr.base)
            if rn not in ("sp", "fp", "x29"):
                continue
            require(not addr.index, "indexed spill overwrite")
            offset = addr.disp + (frame if rn != "sp" else 0)
            if i.writeback:
                require(k == 0 and offset == -size, "unexpected SIMD frame writeback")
                offset = 0
            n = width(register(i, i.operands[0])) * mi
            if offset < base + 48 and offset + n > base:
                stores.add(k)
        require(stores == {first, first + 4, first + 8}, "SIMD save bank overwritten")
        for j in range(3):
            stfirst = 15 - 2 * j
            st = ins[first + 4 * j]
            ld = ins[last + 4 * (2 - j)]
            for i, op in ((st, "stp"), (ld, "ldp")):
                require(
                    i.mnemonic == op
                    and [register(i, a) for a in i.operands[:2]]
                    == [f"d{stfirst}", f"d{stfirst - 1}"]
                    and i.reg_name(i.operands[2].mem.base) == "sp",
                    "different SIMD save/restore",
                )
                off = 0 if i.writeback else i.operands[2].mem.disp
                require(off == base + 16 * j, "different SIMD restore slot")
        # No control may jump past a required save or into the epilogue
        # after a required reload. All normal incoming branches either run
        # the entire restore or enter at the first instruction before it.
        for k, i in ins.items():
            if (
                i.mnemonic == "b"
                or i.mnemonic.startswith("b.")
                or i.mnemonic in ("cbz", "cbnz", "tbnz", "tbz")
            ):
                target = i.operands[-1].imm - pc
                require(
                    k >= first + 12
                    and not last < target <= ret
                    and not first < target < first + 12,
                    "edge bypasses original SIMD frame",
                )
        require(
            modified.intersection(range(last, ret)) == {last, last + 4, last + 8}
            and all(
                ins[k].mnemonic in ("ldp", "add") for k in range(last + 12, ret, 4)
            ),
            "SIMD bank changed after reload",
        )
        result[name] = "physically saves and restores D10 through D15"
    return result
