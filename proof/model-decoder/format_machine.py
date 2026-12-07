"""Execute native formatting cuts, retaining actual byte/vector transfers and branch conditions."""

from capstone.arm64 import ARM64_OP_IMM, ARM64_OP_MEM
from first_max_machine import app, bv, eq
from kv_lifetime_machine import register, require
from prefill_machine import Stack, Trace, bits, plus, rd


class FormatTrace(Trace):
    def walk(self, stop, decisions=()):
        # A set of PCs for branches taken along this cut; a visited set prevents
        # accidentally unrolling a loop or losing an unexamined branch decision.
        take = set(decisions)
        seen = set()
        while not seen or self.pc not in stop:
            pc = self.pc
            require(pc not in seen, f"unclosed format loop at {pc:#x}")
            seen.add(pc)
            ins = self.program[pc]
            op, ops = ins.mnemonic, ins.operands

            def reg(k):
                return register(ins, ops[k])

            if op.startswith(("ld", "st")):
                pair = op in ("stp", "ldp")
                count = 2 if pair else 1
                m = ops[count]
                require(
                    m.type == ARM64_OP_MEM and not m.ext and not m.shift.value,
                    "unsupported native addressing",
                )
                base = ins.reg_name(m.mem.base)
                base = {"fp": "x29", "lr": "x30"}.get(base, base)
                ptr = plus(self.get(base), m.mem.disp)
                if m.mem.index:
                    ptr = app("bvadd", bits(ptr), self.get(ins.reg_name(m.mem.index)))
                for k in range(count):
                    r = reg(k)
                    w = (
                        8
                        if op in ("ldrb", "ldurb", "strb")
                        else 16
                        if op == "strh"
                        else 128
                        if r.startswith("q")
                        else 32
                        if r.startswith("w")
                        else 64
                    )
                    a = plus(ptr, k * w // 8)
                    if op.startswith("ld"):
                        if isinstance(a, Stack):
                            v = self.read(a, w)
                        else:
                            self.loads.append((a, w))
                            v = rd(a, w)
                        if r.startswith("q"):
                            setattr(self, r, v)
                        else:
                            self.put(
                                r, app(f"(_ zero_extend {32 - w})", v) if w < 32 else v
                            )
                    else:
                        v = getattr(self, r) if r.startswith("q") else self.get(r)
                        if w < 32:
                            v = app(f"(_ extract {w - 1} 0)", v)
                        self.store(a, w, v)
                if ins.writeback:
                    self.put(
                        base,
                        plus(ptr, ops[count + 1].imm) if len(ops) > count + 1 else ptr,
                    )
                self.pc += 4
                continue
            if op == "dup":
                require(ins.op_str.startswith("v0.2d, "), "unhandled DUP width")
                v = self.get(reg(1))
                self.q0 = app("concat", v, v)
                self.pc += 4
                continue
            if op in ("adrp", "neg", "csel", "ands", "adds", "cmn", "rev"):
                if op == "adrp":
                    v = bv(ops[1].imm)
                elif op == "neg":
                    v = app("bvneg", self.get(reg(1)))
                elif op == "csel":
                    v = app(
                        "ite",
                        self.flags[ins.op_str.rsplit(", ", 1)[1]],
                        bits(self.get(reg(1))),
                        bits(self.get(reg(2))),
                    )
                elif op == "rev":
                    require(reg(0).startswith("w"), "REV width")
                    word = self.get(reg(1))
                    v = app(
                        "concat",
                        *(
                            app(f"(_ extract {8 * i + 7} {8 * i})", word)
                            for i in range(4)
                        ),
                    )
                elif op == "cmn":
                    n = 32 if reg(0).startswith("w") else 64
                    arg = (
                        bv(ops[1].imm, n)
                        if ops[1].type == ARM64_OP_IMM
                        else bits(self.get(reg(1)))
                    )
                    val = app("bvadd", bits(self.get(reg(0))), arg)
                    self.flags = {"eq": eq(val, bv(0))}
                    self.pc += 4
                    continue
                else:
                    n = 32 if reg(0).startswith("w") else 64
                    z = bits(self.get(reg(1)))
                    arg = (
                        bv(ops[2].imm, n)
                        if ops[2].type == ARM64_OP_IMM
                        else bits(self.get(reg(2)))
                    )
                    v = app("bvand" if op == "ands" else "bvadd", z, arg)
                    self.flags = {
                        "eq": eq(v, bv(0, n)),
                        "ne": app("distinct", v, bv(0, n)),
                    }
                self.put(reg(0), v)
                self.pc += 4
                continue
            if (
                op in ("add", "sub")
                and ops[2].type == ARM64_OP_IMM
                and ops[2].shift.value
            ):
                require(ops[2].shift.value == 12, "unexpected immediate shift")
                self.put(
                    reg(0),
                    plus(
                        self.get(reg(1)),
                        (1 if op == "add" else -1) * (ops[2].imm << 12),
                    ),
                )
                self.pc += 4
                continue
            branch = op.startswith("b.") or op == "cbz"
            branch_taken = pc in take
            if branch_taken:
                take.remove(pc)
            dest = ops[-1].imm if branch or op in ("b", "bl") else None
            ends = {pc + 4}
            if branch or op == "b" or (op == "bl" and dest in stop):
                ends.add(dest)
            if op == "ret":
                ends.add(None)
            self.run(ends, (branch_taken,) if branch else ())
            if op in ("cmp", "subs"):
                self.flags["lo"] = app("not", self.flags["hs"])
                self.flags["ls"] = app("not", self.flags["hi"])
        require(not take, f"unused branch choices {take}")
        return self
