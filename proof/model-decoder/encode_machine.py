"""A64 operations used by the tokenizer's outer integer-only driver."""

from capstone.arm64 import ARM64_OP_IMM, ARM64_OP_MEM, ARM64_SFT_LSL, ARM64_SFT_LSR
from first_max_machine import app, bv, eq, join
from kv_lifetime_machine import register, require
from prefill_machine import bits, plus
from text_machine import TextTrace


class EncodeTrace(TextTrace):
    def execute(self, end, taken=()):
        self.before_regs = self.x.copy()
        self.before_stack = self.stack.copy()
        self.before_sp = self.sp
        take = set(taken)
        seen = set()
        while not seen or self.pc != end:
            pc = self.pc
            require(pc not in seen, f"unexpected encode cycle at {pc:#x}")
            seen.add(pc)
            ins = self.program[pc]
            op, args = ins.mnemonic, ins.operands

            def reg(i):
                return register(ins, args[i])

            if op == "nop":
                pass
            elif op == "adr":
                self.put(reg(0), bv(args[1].imm))
            elif op in ("ldrsb", "ldurb", "ldrb"):
                m = args[1]
                require(
                    m.type == ARM64_OP_MEM
                    and not m.ext
                    and not m.shift.value
                    and reg(0)[0] == "w",
                    "byte load form",
                )
                base = ins.reg_name(m.mem.base)
                base = {"fp": "x29", "lr": "x30"}.get(base, base)
                p = plus(self.get(base), m.mem.disp)
                if m.mem.index:
                    p = app("bvadd", bits(p), self.get(ins.reg_name(m.mem.index)))
                v = self.read(p, 8)
                self.put(
                    reg(0),
                    app(
                        "(_ sign_extend 24)" if op == "ldrsb" else "(_ zero_extend 24)",
                        v,
                    ),
                )
                if ins.writeback:
                    require(
                        len(args) == 3
                        and args[2].type == ARM64_OP_IMM
                        and not m.mem.disp,
                        "byte post-index",
                    )
                    self.put(base, plus(p, args[2].imm))
            elif op == "cmn":
                require(reg(0)[0] == "w" and args[1].type == ARM64_OP_IMM, "CMN form")
                a, b = self.get(reg(0)), bv(-args[1].imm, 32)
                self.flags = {"lt": app("bvslt", a, b), "le": app("bvsle", a, b)}
            elif op == "ccmp":
                require(
                    ins.op_str.endswith(", hs") and args[2].imm == 2, "CCMP HS seed"
                )
                self.flags = {
                    "hi": app(
                        "ite",
                        self.flags["hs"],
                        app("bvugt", self.get(reg(0)), self.get(reg(1))),
                        "true",
                    )
                }
            elif op == "csinc":
                require(
                    ins.op_str.endswith(", ne") and reg(0)[0] == "w", "CSINC NE width"
                )
                self.put(
                    reg(0),
                    app(
                        "ite",
                        self.flags["ne"],
                        self.get(reg(1)),
                        app("bvadd", self.get(reg(2)), bv(1, 32)),
                    ),
                )
            elif op == "eor":
                require(reg(0)[0] == "w" and args[2].type == ARM64_OP_IMM, "EOR width")
                self.put(reg(0), app("bvxor", self.get(reg(1)), bv(args[2].imm, 32)))
            elif op == "udiv" or op == "mul":
                require(
                    reg(0)[0] == "x" and not args[2].shift.value, "64-bit arithmetic"
                )
                lhs, rhs = self.get(reg(1)), self.get(reg(2))
                result = (
                    app("bvmul", lhs, rhs)
                    if op == "mul"
                    else app("ite", eq(rhs, bv(0)), bv(0), app("bvudiv", lhs, rhs))
                )
                self.put(reg(0), result)
            elif op == "orr" and args[2].type != ARM64_OP_IMM:
                w = 32 if reg(0)[0] == "w" else 64
                require(
                    not args[2].ext and args[2].shift.type in (0, ARM64_SFT_LSL),
                    "ORR form",
                )
                self.put(
                    reg(0),
                    app(
                        "bvor",
                        self.get(reg(1)),
                        app("bvshl", self.get(reg(2)), bv(args[2].shift.value, w)),
                    ),
                )
            elif op == "add" and args[2].shift.value:
                require(
                    args[2].type != ARM64_OP_IMM
                    and args[2].shift.type in (ARM64_SFT_LSL, ARM64_SFT_LSR)
                    and not args[2].ext
                    and reg(0)[0] == "x",
                    "scaled ADD",
                )
                self.put(
                    reg(0),
                    app(
                        "bvadd",
                        bits(self.get(reg(1))),
                        app(
                            "bvshl"
                            if args[2].shift.type == ARM64_SFT_LSL
                            else "bvlshr",
                            self.get(reg(2)),
                            bv(args[2].shift.value),
                        ),
                    ),
                )
            else:
                branch = op.startswith("b.") or op in ("cbz", "cbnz", "tbnz", "tbz")
                stops = {pc + 4}
                if branch or op == "b" or (op == "bl" and args[0].imm == end):
                    stops.add(args[-1].imm)
                if op == "ret":
                    stops.add(None)
                decision = pc in take
                if decision:
                    require(branch, "taken nonbranch")
                    take.remove(pc)
                self.walk(stops, [decision] if branch else [])
                continue
            self.pc += 4
        require(not take, f"unvisited branches {take}")
        return self

    def preserved(self, regs, local_slots=()):
        # Compare against the incoming bank and every live private stack cell.
        # Selected slots may hold new loop counters or temporary records.
        def unmodified(k):
            off, width = k
            return not any(
                off < end and start < off + width // 8 for start, end in local_slots
            )

        before = {k: v for k, v in self.before_stack.items() if unmodified(k)}
        after = {k: v for k, v in self.stack.items() if unmodified(k)}
        return join(
            eq(bits(self.sp), bits(self.before_sp)),
            *(eq(bits(self.x[i]), bits(self.before_regs[i])) for i in regs),
            "false"
            if before.keys() != after.keys()
            else join(*(eq(bits(before[k]), bits(after[k])) for k in before)),
        )
