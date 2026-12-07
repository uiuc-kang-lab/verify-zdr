#!/usr/bin/env python3
"""Check the normal machine path that retires each native head-normalization buffer."""

import argparse
from collections import Counter
import json
from pathlib import Path
import struct
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "direct-kv"))
from check_numerical import require, ROOT, changed
from check_decoder import integration
from check_norm_body import prove, full_trace_queries
from norm_body import NormLayout
from check_large_zero import solve
from kv_lifetime_machine import decoded
from capstone.arm64 import ARM64_OP_MEM


def local(code, pc):
    return {addr - pc: ins for addr, ins in decoded(code, pc).items()}


def expect(ins, offset, expression):
    item = ins[offset]
    require(
        (item.mnemonic + " " + item.op_str).strip() == expression,
        f"unexpected instruction at {offset:#x}: {item.mnemonic} {item.op_str}",
    )


def local_edges(ins, pc):
    edges = {}
    for k, i in ins.items():
        if k >= 0x248 or i.mnemonic == "ret":
            edges[k] = []
        elif i.mnemonic == "b":
            edges[k] = [i.operands[-1].imm - pc]
        elif i.mnemonic.startswith("b.") or i.mnemonic in ("cbz", "cbnz"):
            edges[k] = [k + 4, i.operands[-1].imm - pc]
        else:
            require(
                i.mnemonic not in ("br", "blr", "tbz", "tbnz"),
                "unaccounted control flow",
            )
            edges[k] = [k + 4]
    return edges


def reaches(edges, start, ends, excluded=None):
    todo = [start]
    seen = set()
    while todo:
        i = todo.pop()
        if i == excluded or i in seen:
            continue
        if i in ends:
            return True
        seen.add(i)
        todo.extend(edges[i])
    return False


def check_frame(ins):
    for i, s in {
        0: "stp x29, x30, [sp, #-0x60]!",
        0x18: "mov x29, sp",
        0x1C: "sub sp, sp, #0x230",
        0x50: "add x25, sp, #0x20",
        0xF0: "add x3, sp, #0x20",
        0xF4: "mov w1, #0x80",
        0xFC: "mov w4, #0x80",
        0x15C: "movi v6.2d, #0000000000000000",
        0x1C8: "stur x25, [x29, #-0x10]",
        0x1DC: "ldur x8, [x29, #-0x10]",
        0x228: "add sp, sp, #0x230",
        0x240: "ldp x29, x30, [sp], #0x60",
        0x244: "ret",
    }.items():
        expect(ins, i, s)
    # Prove the two independent producers (X3 before norm, X25 before
    # wipe) agree throughout the executable. BL itself only sets LR.
    allowed = {
        "sp": {0, 0x1C, 0x228, 0x240},
        "fp": {0x18, 0x240},
        "x25": {0x50, 0x238},
        "v6": {0x34, 0x15C},
    }
    observed = {k: set() for k in allowed}
    for k, i in ins.items():
        if k > 0x244:
            continue
        for reg in i.regs_access()[1]:
            r = i.reg_name(reg)
            if r in ("w25", "x29"):
                r = {"w25": "x25", "x29": "fp"}[r]
            if r in ("b6", "h6", "s6", "d6", "q6"):
                r = "v6"
            if r in allowed:
                observed[r].add(k)
    require(observed == allowed, "unknown scratch or zero-register producer")
    for k in range(0xF4, 0x100, 4):
        require(
            "x3" not in {ins[k].reg_name(n) for n in ins[k].regs_access()[1]},
            "norm output pointer clobbered",
        )
    # The frame pointer is active SP + 560, so its spill is at +544,
    # immediately above the 512 bytes starting at +32.
    for k in range(0x1CC, 0x1DC, 4):
        require(not ins[k].mnemonic.startswith("st"), "intervening alias-spill store")
    for k in range(0x1E0, 0x224, 4):
        require(
            "x8" not in {ins[k].reg_name(n) for n in ins[k].regs_access()[1]},
            "wipe destination clobbered",
        )
    for k in range(0x228, 0x248, 4):
        require(
            ins[k].mnemonic in ("add", "ldp", "ret"), "post-clear normal return store"
        )


def clear(ins, pc):
    check_frame(ins)
    edges = local_edges(ins, pc)
    exits = {0xA0, 0x244}
    require(
        reaches(edges, 0x104, {0xA0}) and reaches(edges, 0x104, {0x244}),
        "infeasible head endpoints",
    )
    rows = []
    for k in range(0x1E4, 0x224, 4):
        i = ins[k]
        require(
            i.mnemonic == "stp" and not i.writeback and len(i.operands) == 3,
            "non-pair scratch store",
        )
        a, b, m = i.operands
        require(
            i.reg_name(a.reg) == i.reg_name(b.reg) == "q6"
            and m.type == ARM64_OP_MEM
            and i.reg_name(m.mem.base) == "x8"
            and not m.mem.index,
            "wrong zero source or scratch address",
        )
        rows.append((m.mem.disp, 32))
    require(
        Counter(j for a, n in rows for j in range(a, a + n)) == Counter(range(512)),
        "zero stores do not cover every scratch byte exactly once",
    )
    for k in (0x15C, 0x1C8, 0x1DC, *range(0x1E4, 0x224, 4)):
        require(
            not reaches(edges, 0x104, exits, k), f"normal path bypasses clear at {k:#x}"
        )
    for k in (0x18, 0x1C, 0x50, 0xF0, 0xF4, 0xFC):
        require(
            not reaches(edges, 0, {0x100}, k),
            "normalization skips scratch pointer setup",
        )
    return rows


def counter_flow(ins, pc):
    # These are the actual flag and count producers for the three loops.
    # The floating-point operations never feed a conditional branch.
    fields = {
        0x24: "lsl x23, x3, #7",
        0x28: "mov w8, #0x40000",
        0x2C: "mov w9, #0x3f",
        0x30: "mov w10, #4",
        0x3C: "cmp x23, #0x40, lsl #12",
        0x44: "mov x19, x1",
        0x48: "csel x24, x23, x8, hi",
        0x4C: "mov x0, xzr",
        0x54: "sub x8, x24, x23",
        0x60: "lsr x8, x8, #1",
        0x64: "cmp x8, #0x3f",
        0x68: "csel x8, x8, x9, lo",
        0x74: "add x11, x8, #1",
        0x7C: "mvn x8, x8",
        0x80: "ands x9, x11, #3",
        0x84: "csel x9, x10, x9, eq",
        0x8C: "sub x10, x11, x9",
        0x90: "add x8, x8, x9",
        0x94: "stp x8, x10, [sp, #8]",
        0xA0: "add x22, x0, #0x80",
        0xA8: "cmp x22, x19",
        0x104: "cmp x24, x23",
        0x114: "ldr x10, [sp, #8]",
        0x128: "adds x10, x10, #4",
        0x158: "ldr x9, [sp, #0x10]",
        0x168: "add x0, x23, x9, lsl #1",
        0x174: "sub x9, x9, #0x40",
        0x180: "lsr x12, x0, #0x12",
        0x18C: "adds x9, x9, #1",
        0x19C: "add x0, x0, #2",
        0x1D4: "cmp x22, x19",
        0x1E0: "mov x0, x22",
    }
    for k, v in fields.items():
        expect(ins, k, v)
    br = {
        0x20: ("cbz", 0x228),
        0xE8: ("b.hi", 0x248),
        0x108: ("b.ne", 0x114),
        0x110: ("b", 0x15C),
        0x154: ("b.ne", 0x124),
        0x184: ("cbnz", 0x25C),
        0x1C4: ("b.lo", 0x180),
        0x224: ("b.lo", 0xA0),
    }
    edges = local_edges(ins, pc)
    require(
        ins[0x20].reg_name(ins[0x20].operands[0].reg) == "x1"
        and ins[0x184].reg_name(ins[0x184].operands[0].reg) == "x12",
        "wrong length or table guard",
    )
    for k, (op, target) in br.items():
        require(
            ins[k].mnemonic == op and edges[k][-1] == target,
            "different loop or failure branch",
        )
    require(
        {
            k
            for k in edges
            if k < 0x248 and (len(edges[k]) == 2 or ins[k].mnemonic == "b")
        }
        == set(br),
        "extra head branch",
    )
    flags = {
        k
        for k, i in ins.items()
        if k < 0x248 and "nzcv" in {i.reg_name(n) for n in i.regs_access()[1]}
    }
    require(
        flags == {0x3C, 0x64, 0x80, 0xA8, 0x104, 0x128, 0x18C, 0x1D4},
        "unexpected flag producer",
    )
    # For every allowed position the native min, mask and conditional
    # select choose 60 vector lanes and four scalar lanes. Negative integer
    # counters below denote their unsigned two's complement encodings.
    for pos in range(2048):
        table_ix = pos << 7
        upper = max(table_ix, 262144)
        bound = min((upper - table_ix) >> 1, 63)
        step = (bound + 1) & 3 or 4
        vector_start = ~bound + step
        scalar_start = bound + 1 - step
        require(
            upper != table_ix and vector_start == -60 and scalar_start == 60,
            "different vector trip count",
        )
        require(
            all((table_ix + 2 * j) >> 18 == 0 for j in range(scalar_start, 64)),
            "table bound failure",
        )
    counts = {}
    for width in (1024, 2048):
        ends = list(range(128, width + 1, 128))
        require(
            ends[-1] == width and all(end <= width for end in ends), "head width guard"
        )
        counts[width] = len(ends)
    return counts


def protected_counts(ins):
    # Between the paired producer/consumer instructions, no other GPR
    # write may change that particular loop input. A norm call restores
    # nonvolatiles; its checked result is used below.
    def keep(reg, a, b):
        names = {reg, "w" + reg[1:]}
        for k in range(a, b, 4):
            i = ins[k]
            if i.mnemonic in ("cmp", "tst"):
                continue
            require(
                not names & {i.reg_name(n) for n in i.regs_access()[1]},
                f"changed live loop register {reg} at {k:#x}",
            )

    for name, a, b in [
        ("x19", 0x48, 0x228),
        ("x22", 0xA4, 0x224),
        ("x23", 0x28, 0x224),
        ("x24", 0x4C, 0x228),
        ("x0", 0x50, 0xA0),
        ("x10", 0x118, 0x128),
        ("x10", 0x12C, 0x158),
        ("x9", 0x15C, 0x174),
        ("x9", 0x178, 0x18C),
        ("x9", 0x190, 0x1C8),
        ("x0", 0x16C, 0x19C),
        ("x0", 0x1A0, 0x1C8),
        ("x0", 0x1E4, 0x224),
    ]:
        keep(name, a, b)
    # All bounded rotary stores outside the stack use the caller's output
    # vector. X21/X27 advance by exactly one 128-word head at the end.
    for k, s in {
        0x38: "mov x28, x0",
        0x58: "add x27, x28, #0x100",
        0x5C: "mov x21, x28",
        0x118: "add x8, x25, #0x100",
        0x11C: "mov x9, x27",
        0x14C: "stur q1, [x9, #-0x100]",
        0x150: "str q0, [x9], #0x10",
        0x164: "lsl x11, x9, #2",
        0x178: "add x10, x21, x11",
        0x1B8: "str s2, [x10]",
        0x1BC: "str s0, [x10, #0x100]",
        0x1C0: "add x10, x10, #4",
        0x1D0: "add x27, x27, #0x200",
        0x1D8: "add x21, x21, #0x200",
        0x9C: "str x8, [sp, #0x18]",
    }.items():
        expect(ins, k, s)
    for name, a, b in [
        ("x28", 0x3C, 0x224),
        ("x21", 0x60, 0x1D8),
        ("x27", 0x5C, 0x1D0),
        ("x9", 0x120, 0x150),
        ("x10", 0x17C, 0x1C0),
    ]:
        keep(name, a, b)
    for k in range(0xA4, 0xE8, 4):
        if k == 0xA8:
            continue
        i = ins[k]
        require(
            i.mnemonic == "stp"
            and [i.reg_name(a.reg) for a in i.operands[:2]] == ["q6", "q6"]
            and i.reg_name(i.operands[2].mem.base) == "sp"
            and not i.writeback,
            "initial scratch store",
        )
    initial = {ins[k].operands[2].mem.disp for k in range(0xA4, 0xE8, 4) if k != 0xA8}
    require(initial == set(range(32, 544, 32)), "initial stores alias control slots")
    writes = {k for k, i in ins.items() if k <= 0x244 and i.mnemonic.startswith("st")}
    require(
        writes
        == {0, 4, 8, 12, 16, 20, 0x94, 0x9C, 0x14C, 0x150, 0x1B8, 0x1BC, 0x1C8}
        | (set(range(0xA4, 0xE8, 4)) - {0xA8})
        | set(range(0x1E4, 0x224, 4)),
        "unaccounted store in the head helper",
    )


def caller(step, pc, head):
    for k, text in {
        0: "sub sp, sp, #0xe0",
        0x48: "mov x19, x0",
        0x4C: "ldr x23, [x8, #0x28]!",
        0xDC: "mov w8, #0x4068",
        0xE8: "add x26, x19, x8",
        0x118: "ldp x20, x8, [x19]",
        0x130: "cmp x20, #1",
        0x388: "mov w25, #2",
        0x444: "mov w1, #0x800",
        0x448: "mov x3, x23",
        0x474: "mov w8, #0x2068",
        0x478: "add x0, x19, x8",
        0x4A4: "mov x0, x26",
        0x4A8: "mov w1, #0x400",
        0x4AC: "mov x3, x23",
    }.items():
        expect(step, k, text)
    require(
        step[0x12C].mnemonic == "cbz"
        and step[0x134].mnemonic == "b.ne"
        and step[0x134].operands[0].imm == pc + 0x370,
        "different BF16 path",
    )
    for start, end in [(0x448, 0x47C), (0x4AC, 0x4BC)]:
        for k in range(start, end, 4):
            i = step[k]
            require(
                i.mnemonic not in ("b", "bl", "blr", "br")
                and not i.mnemonic.startswith("b.")
                and not {"w1", "x1"} & {i.reg_name(n) for n in i.regs_access()[1]},
                "changed caller head width",
            )
    calls = {
        k for k, i in step.items() if i.mnemonic == "bl" and i.operands[0].imm == head
    }
    require(calls == {0x234, 0x344, 0x47C, 0x4BC}, "unaccounted decoder head call")
    return {
        "query_BF16_bl": hex(pc + 0x47C),
        "key_BF16_bl": hex(pc + 0x4BC),
        "word_widths": [2048, 1024],
        "decoder_local_frame_bytes": 224,
    }


def mutation_tests(code, pc):
    results = {}

    def one(name, k, new, needle):
        try:
            clear(local(changed(code, k, new), pc), pc)
        except ValueError as e:
            require(needle in str(e), str(e))
            results[name] = str(e)
        else:
            raise ValueError("surviving " + name)

    at = lambda off: struct.unpack_from("<I", code, off)[0]
    one("repeat_first_vector_pair", 0x1E8, at(0x1E4), "every scratch byte")
    one("write_nonzero_vector", 0x15C, 0x6F07E7E6, "unexpected instruction")
    one(
        "clear_different_pointer", 0x50, at(0x50) + (16 << 10), "unexpected instruction"
    )
    one(
        "skip_clear_after_rotary",
        0x1C4,
        0x14000000 | ((0x224 - 0x1C4) // 4),
        "bypasses clear",
    )
    return results


def geometry(solver, pairs):
    # Active SP and the output pointer are arbitrary. Endpoints are
    # mathematical addresses under the explicit non-wrapping ABI premise.
    regions = " ".join(
        f"(and (<= (+ out {offset}) j) (< j (+ out {offset + length})))"
        for offset, length in pairs
    )
    domain = """(set-logic QF_LIA)
(declare-const entry Int)(declare-const j Int)(declare-const pos Int)
(declare-const h Int)(declare-const i Int)
(assert (and (<= 656 entry)(< entry 18446744073709551616)(= (mod entry 16) 0)
             (<= 0 pos)(< pos 2048)(<= 0 h)(< h 16)(<= 0 i)(< i 64)))
(define-fun sp () Int (- entry 656))(define-fun fp () Int (- entry 96))
(define-fun out () Int (+ sp 32))(define-fun end () Int (+ out 512))
"""
    goals = {
        "all_and_only_normalized_bytes_written": f"(= (and (<= out j)(< j end)) (or {regions}))",
        "spill_adjacent_to_scratch": "(= end (- fp 16))",
        "scratch_inside_frame": "(and (<= sp out)(<= end fp)(<= (+ (- fp 16) 8) fp))",
        "caller_save_area_disjoint": "(and (<= end fp)(= (+ fp 96) entry))",
        "head_and_table_lanes": "(and (< (+ (* 128 pos) (* 2 i) 1) 262144)(< (+ (* h 128) i 64) 2048))",
    }
    answers = solve(
        solver,
        domain
        + "(check-sat)\n"
        + "".join(
            f"(push)(assert (not {g}))(check-sat)(pop)\n" for g in goals.values()
        ),
    )
    require(
        answers == ["sat"] + ["unsat"] * len(goals),
        "scratch frame/range obligation failed",
    )
    return dict(zip(goals, answers[1:]))


def run(elf, solver, controls):
    layout = json.loads((HERE / "layout.json").read_text())
    entries = layout["entries"]
    with tempfile.TemporaryDirectory() as tmp:
        dest = Path(tmp)
        integration.bind_code(elf, dest, layout["sha256"], entries)
        code = {
            k: (dest / (k + ".bin")).read_bytes()
            for k in ("head", "norm", "model_step", "sqrtf")
        }
    pc, norm, sqrt, step = [
        int(entries[k]["pc"], 16) for k in ("head", "norm", "sqrtf", "model_step")
    ]
    ins = local(code["head"], pc)
    require(len(ins) == 155 and len(code["head"]) == 620, "wrong complete helper")
    require(
        [k for k, i in ins.items() if i.mnemonic == "bl" and k < 0x248] == [0x100]
        and ins[0x100].operands[0].imm == norm,
        "different actual normalization",
    )
    pairs = clear(ins, pc)
    counts = counter_flow(ins, pc)
    protected_counts(ins)
    call = caller(local(code["model_step"], step), step, pc)
    norm_model = NormLayout(norm, sqrt, norm + 0xDC, norm + 0x68, norm + 0x1A8)
    checks, trace = prove(code["norm"], 128, pc + 0x104, norm_model)
    require(
        all(checks.values()) and checks["preserved_registers"],
        "unproved linked norm return",
    )
    queries = full_trace_queries(code["norm"], solver, 128, pc + 0x104, norm_model)
    return {
        "elf_sha256": layout["sha256"],
        "source_tree": "4e22df1331d193623c090ffdf7d45b6205e1f36e",
        "helper": entries["head"],
        "call_sites": call,
        "norm_call": hex(pc + 0x100),
        "norm_return": hex(pc + 0x104),
        "exhaustive_positions": 2048,
        "head_iterations": counts,
        "scratch_relative_to_active_helper_sp": [32, 544],
        "helper_frame_bytes": 656,
        "zero_pairs_relative_to_scratch": pairs,
        "geometry": geometry(solver, pairs),
        "all_bytes_overwritten_per_head": 512,
        "normal_helper_ret": hex(pc + 0x244),
        "rmsnorm": {"claims": checks, "trace": trace, "smt": queries},
        "mutations": mutation_tests(code["head"], pc) if controls else {},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    print(json.dumps(run(args.elf, args.solver, args.controls), indent=2))
