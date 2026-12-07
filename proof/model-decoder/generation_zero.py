"""Discharge every byte length used by generation's public zero fills."""

from capstone.arm64 import ARM64_OP_MEM

from check_large_zero import solve
from kv_lifetime_machine import decoded, register, require
from large_zero import END, PC, query_set


def short_zero(code, n):
    """Exact offsets relative to the arbitrary destination; n <= 96."""
    regs = {"x0": 0, "x1": 0, "x2": n}
    zero = set()
    writes = set()
    visited = set()
    pc = PC
    while pc not in visited and pc in code:
        ins = code[pc]
        visited.add(pc)
        pc += 4
        args = ins.operands

        def reg(i):
            return register(ins, args[i])

        op = ins.mnemonic
        if (op, ins.op_str) == ("dup", "v0.16b, w1"):
            zero.add("q0")
        elif (op, ins.op_str) == ("mov", "x1, v0.d[0]") and "q0" in zero:
            zero.update(("x1", "w1"))
        elif (op, ins.op_str) == ("add", "x4, x0, x2"):
            regs["x4"] = n
        elif op == "cmp" and reg(0) == "x2":
            compared = args[1].imm
        elif op in ("b.hs", "b.hi"):
            if n >= compared if op == "b.hs" else n > compared:
                pc = args[0].imm
        elif op in ("tbz", "tbnz") and reg(0) == "w2":
            if bool(n & (1 << args[1].imm)) == (op == "tbnz"):
                pc = args[2].imm
        elif op == "cbz" and reg(0) == "x2":
            if n == 0:
                pc = args[1].imm
        elif op in ("str", "stur", "strb", "sturh", "stp"):
            pair = op == "stp"
            register_count = 2 if pair else 1
            mem = args[register_count]
            require(
                mem.type == ARM64_OP_MEM and not mem.mem.index and not ins.writeback,
                "short zero addressing",
            )
            require(
                all(reg(i) in zero for i in range(register_count)),
                "nonzero short store",
            )
            base = ins.reg_name(mem.mem.base)
            require(base in ("x0", "x4"), "short store base")
            at = regs[base] + mem.mem.disp
            width = (
                1
                if op == "strb"
                else 2
                if op == "sturh"
                else {"q0": 16, "x1": 8, "w1": 4}[reg(0)]
            )
            writes.update(range(at, at + width * register_count))
        elif op == "ret" and not args:
            require(writes == set(range(n)), f"short zero byte coverage at length {n}")
            return visited
        else:
            raise ValueError(
                f"unexpected short zero instruction at {ins.address:#x}: {op}"
            )
    raise ValueError("short zero did not return")


def all_lengths(raw, solver):
    code = decoded(raw, PC)
    visited = set.union(*(short_zero(code, n) for n in range(97)))
    checked = {}
    # These disjoint routes include the path from +148 directly to +220 when
    # n<160; the machine then never reads DCZID_EL0.
    for name, label, before_probe, condition in (
        ("simd_below_160", "simd", True, "(< n 160)"),
        (
            "simd_after_probe",
            "simd",
            False,
            "(and (>= n 160) (not (= (mod idreg 32) 4)))",
        ),
        ("zva_after_probe", "zva", False, "(and (>= n 160) (= (mod idreg 32) 4))"),
    ):
        defs, claims, seen = query_set(raw, label, before_probe=before_probe)
        visited.update(PC + i for i in seen)
        pre = f"""(set-logic QF_LIA)
(declare-const d Int)(declare-const n Int)(declare-const i Int)
(declare-const a Int)(declare-const idreg Int)
(assert (and (<= 64 d) (> n 96) (< (+ d n) {END}) (<= 0 idreg) (< idreg {END})))
"""
        # Check the native dispatch predicate for every input, then check the
        # write and induction goals under the actual guard for that path.
        route = solve(
            solver, pre + defs + f"(assert (not {claims['route']}))(check-sat)"
        )
        require(route == ["unsat"], f"{name}: wrong zero dispatch")
        goals = {k: g for k, g in claims.items() if k != "route"}
        probes = "".join(
            f"(push)(assert (not {g}))(check-sat)(pop)" for g in goals.values()
        )
        answers = solve(
            solver, pre + defs + f"(assert {condition})(check-sat)" + probes
        )
        require(answers[0] == "sat", f"{name}: empty native path")
        for goal, answer in zip(goals, answers[1:], strict=True):
            require(answer == "unsat", f"{name}: {goal}")
        checked[name] = len(claims)
    # All instruction words except the padding NOP at +44 are reachable.
    require(visited == set(code) - {PC + 44}, "uncovered native zero instruction")
    return {
        "short_lengths": 97,
        "large_path_obligations": checked,
        "distinct_instructions": len(visited),
    }
