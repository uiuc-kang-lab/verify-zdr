"""Symbolic A64 control, memory and data transitions for the linked KV append."""

import struct

from check_matvec import both, eq, footprints
from kv_copy import MEMCPY
from matvec_machine import State, add, extract, shl, sub, word_at, write_word
from norm_call_path import STEP
from transition import bv, signed

BEGIN = 0xB3EF44
GUARD = 0xB3EF68
LOOP = 0xB3EFC0
DONE = 0xB3EFE4
REJECT = 0xB3F2C0
BOUNDS = 0xB3F60C
ATTENTION = 0xB3ADE0


class CacheCut(State):
    def go(self, stops, decisions=()):
        choices = iter(decisions)
        while not self.pcs or self.pc not in stops:
            pc = self.pc
            if not BEGIN <= pc < 0xB3F044 or len(self.pcs) > 80:
                raise ValueError(f"unexpected cache control transfer to {pc:#x}")
            self.pcs.append(pc)
            (op,) = struct.unpack_from("<I", self.code, pc - STEP)
            d, n, m = op & 31, (op >> 5) & 31, (op >> 16) & 31
            base = self.sp if n == 31 else self.x[n]
            self.pc += 4
            if op & 0xFF800000 in (0x52800000, 0x72800000):
                shift = ((op >> 21) & 1) * 16
                immediate = ((op >> 5) & 65535) << shift
                self.put(
                    d,
                    bv(immediate)
                    if op >> 24 == 0x52
                    else f"(bvor (bvand {self.x[d]} {bv(0xFFFFFFFF ^ (65535 << shift))}) {bv(immediate)})",
                )
            elif op & 0xFFE0FFE0 == 0xAA0003E0:
                self.put(d, bv(0) if m == 31 else self.x[m])
            elif op & 0xFF200000 in (0x8B000000, 0xCB000000, 0xEB000000):
                a, b = self.x[n], shl(self.x[m], (op >> 10) & 63)
                if op >> 24 == 0xEB:
                    self.compare(a, b)
                if d != 31:
                    self.put(d, add(a, b) if op >> 24 == 0x8B else sub(a, b))
            elif op & 0x9F000000 == 0x91000000:
                imm = ((op >> 10) & 4095) << (12 if op & (1 << 22) else 0)
                if op & (1 << 29):
                    self.compare(base, bv(imm))
                if d != 31:
                    self.put(d, sub(base, imm) if op & (1 << 30) else add(base, imm))
            elif op & 0xFFC00000 == 0xA9400000:
                a = add(base, bv(8 * signed((op >> 15) & 127, 7) & ((1 << 64) - 1)))
                for j, r in enumerate((d, (op >> 10) & 31)):
                    self.put(r, self.load(add(a, 8 * j), 8))
            elif (
                op & 0xFFC00000 in (0x39400000, 0xF9400000, 0xF9000000)
                or op & 0xFFE00C00 == 0xF8400000
            ):
                size = 1 if op >> 24 == 0x39 else 8
                offset = (
                    signed((op >> 12) & 511, 9) if op >> 24 == 0xF8 else size * ((op >> 10) & 4095)
                )
                a = add(base, bv(offset & ((1 << 64) - 1)))
                if op & (1 << 22):
                    val = self.load(a, size)
                    self.put(d, f"((_ zero_extend 56) {val})" if size == 1 else val)
                else:
                    self.store(a, size, self.x[d])
            elif op & 0xFFE0EC00 in (0xB8606800, 0xB8206800):  # [Xn,Xm,LSL #0 or #2]
                a = add(base, shl(self.x[m], 2 if op & (1 << 12) else 0))
                if op & (1 << 22):
                    self.put(d, f"((_ zero_extend 32) {self.load(a, 4)})")
                else:
                    self.store(a, 4, extract(self.x[d], 0, 32))
            elif op & 0xFF000010 == 0x54000000 or op & 0xFF000000 == 0x34000000:
                if op >> 24 == 0x34:
                    cond = eq(extract(self.x[d], 0, 32), bv(0, 32))
                else:
                    cond = {
                        0: self.zero,
                        1: f"(not {self.zero})",
                        2: self.carry,
                        3: f"(not {self.carry})",
                    }[op & 15]
                take = next(choices)
                self.guard.append(cond if take else f"(not {cond})")
                if take:
                    self.pc = pc + 4 * signed((op >> 5) & 0x7FFFF, 19)
            elif op >> 26 in (5, 37):
                if op >> 26 == 37:
                    self.put(30, bv(self.pc))
                self.pc = pc + 4 * signed(op & 0x3FFFFFF, 26)
            else:
                raise ValueError(f"unsupported cache instruction {op:08x} at {pc:#x}")
        if next(choices, None) is not None:
            raise ValueError("unused cache branch decision")
        return self


def cuts(code):
    groups = {}

    def save(name, s, pre, checks):
        groups[name] = (s, pre, checks)

    for n, start, src, dst, lr in [
        ("key", BEGIN, 16488, 272, 0xB3EF54),
        ("value", 0xB3EF54, 20584, 4368, GUARD),
    ]:
        s = CacheCut(code, start)
        s.x[19], s.x[22], s.x[27] = "obj", add("sp", 272), bv(16488)
        s.go({MEMCPY, MEMCPY + 4})
        save(
            n + "_staging",
            s,
            "true",
            {
                "linked_call": eq(bv(s.pc), bv(MEMCPY)),
                "original_link": eq(s.x[30], bv(lr)),
                "source": eq(s.x[1], add("obj", src)),
                "destination": eq(s.x[0], add("sp", dst)),
                "bytes": eq(s.x[2], bv(4096)),
                "frame": eq(s.mem, "mem"),
                "incoming_live": both(
                    eq(s.x[19], "obj"),
                    eq(s.x[22], add("sp", 272)),
                    eq(s.x[25], "x25"),
                    eq(s.x[26], "x26"),
                    eq(s.x[27], bv(16488)),
                    eq(s.sp, "sp"),
                ),
            },
        )
    meta = lambda off, size=8: word_at("mem", add("obj", off), size)
    conditions = [
        eq(meta(40), meta(32)),
        f"(distinct x26 {meta(48)})",
        f"(distinct {meta(56)} {bv(2048)})",
        eq(meta(88, 1), bv(0, 8)),
        f"(bvult {sub(meta(72), meta(80))} {bv(2048)})",
    ]
    failures = ("full_position", "pending_layer", "width", "inactive", "short_storage")
    for i in range(6):
        good = i == 5
        s = CacheCut(code, GUARD)
        s.x[19] = "obj"
        s.go({REJECT, LOOP}, [False] * i + ([] if good else [True]))
        domain = both(*(f"(not {x})" for x in conditions[:i]), *([] if good else [conditions[i]]))
        g = {
            "exact_guard": eq(both(*s.guard), domain),
            "frame": eq(s.mem, "mem"),
            "target": eq(bv(s.pc), bv(LOOP if good else REJECT)),
        }
        g["caller_live"] = both(
            eq(s.x[19], "obj"), *(eq(s.x[j], f"x{j}") for j in (22, 25, 26, 27)), eq(s.sp, "sp")
        )
        if good:
            g["live_fields"] = both(
                eq(s.x[0], meta(80)),
                eq(s.x[1], meta(72)),
                eq(s.x[9], meta(64)),
                eq(s.x[10], bv(0)),
                eq(s.x[8], meta(40)),
            )
        save("ready" if good else failures[i], s, "true", g)
    for last in (False, True):
        s = CacheCut(code, LOOP)
        s.x[0], s.x[1], s.x[9], s.x[10], s.x[19], s.x[22] = (
            "used",
            "limit",
            "cache",
            "offset",
            "obj",
            "record",
        )
        s.go({LOOP, DONE}, [False, False, last])
        target = add("cache", shl("used", 2))
        counter = add("obj", 80)
        source = add("record", "offset")
        nxt = add("used", 1)
        end = eq(add("offset", 4), bv(8192))
        w = word_at("mem", source, 4)
        mem = write_word(write_word("mem", target, 4, w), counter, 8, nxt)
        untouched = both(
            *(f"(distinct probe {add(target, j)})" for j in range(4)),
            *(f"(distinct probe {add(counter, j)})" for j in range(8)),
        )
        no_alias = both(
            *(f"(distinct {add(target, i)} {add(counter, j)})" for i in range(4) for j in range(8))
        )
        save(
            "last_word" if last else "next_word",
            s,
            "true",
            {
                "exact_guard": eq(
                    both(*s.guard), both("(bvult used limit)", end if last else f"(not {end})")
                ),
                "exact_write_relation": eq(s.mem, mem),
                "loads": footprints(s.reads, [(source, 4)]),
                "stores": footprints(s.stores, [(target, 4), (counter, 8)]),
                "written_word": f"(=> {no_alias} {eq(word_at(s.mem, target, 4), w)})",
                "updated_length": eq(word_at(s.mem, counter, 8), nxt),
                "all_other_bytes": f"(=> {untouched} (= (select {s.mem} probe) (select mem probe)))",
                "next_indices": both(eq(s.x[0], nxt), eq(s.x[10], add("offset", 4))),
                "loop_live": both(
                    eq(s.x[1], "limit"),
                    eq(s.x[9], "cache"),
                    eq(s.x[19], "obj"),
                    eq(s.x[22], "record"),
                    *(eq(s.x[i], f"x{i}") for i in (8, 25, 26, 27, 29, 30)),
                ),
            },
        )
    # Establish the two possible loop escape edges separately; the legal shape
    # eliminates both before applying the word induction.
    for name, dest, choices, cond in [
        ("equal_used", 0xB3EFB0, [True], eq("x0", "x1")),
        ("excess_used", BOUNDS, [False, True], "(bvugt x0 x1)"),
    ]:
        s = CacheCut(code, LOOP).go({dest}, choices)
        save(name, s, "true", {"guard": eq(both(*s.guard), cond), "no_store": eq(s.mem, "mem")})
    s = CacheCut(code, DONE)
    s.x[19], s.x[25], s.x[26] = "obj", add("obj", 8296), bv(0)
    s.go({ATTENTION, ATTENTION + 4}, [True])
    written = write_word(write_word("mem", add("obj", 48), 8, bv(1)), "sp", 8, bv(2048))
    args = [
        add("obj", 24),
        bv(0),
        word_at("mem", add("sp", 128), 8),
        add("obj", 8296),
        bv(2048),
        add("obj", 61544),
        bv(2048),
        add("obj", 24680),
    ]
    pre = eq(meta(24), bv(28))
    save(
        "attention",
        s,
        pre,
        {
            "layer_zero_nonterminal": both(*s.guard),
            "all_register_arguments": both(*(eq(a, b) for a, b in zip(s.x, args))),
            "state_and_stack_argument": eq(s.mem, written),
            "original_return_address": eq(s.x[30], bv(0xB3F044)),
            "only_stores": footprints(s.stores, [(add("obj", 48), 8), ("sp", 8)]),
            "linked_target": eq(bv(s.pc), bv(ATTENTION)),
        },
    )
    return groups
