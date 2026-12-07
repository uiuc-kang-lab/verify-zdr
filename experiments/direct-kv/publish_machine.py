"""Bit-vector and byte-array transitions of the candidate's direct publication cuts."""

from capstone.arm64 import ARM64_OP_IMM, ARM64_OP_REG, ARM64_OP_MEM, ARM64_SFT_LSL
from matvec_machine import State, add, sub, shl, extract
from transition import bv


def zext(v, n):
    return f"((_ zero_extend {64 - n}) {v})" if n < 64 else v


class Path(State):
    def __init__(self, code, pc):
        super().__init__(b"", pc)
        self.ins = code

    def reg(self, ins, oid):
        return {"fp": "x29", "lr": "x30"}.get(ins.reg_name(oid), ins.reg_name(oid))

    def get(self, n):
        if n == "sp":
            return self.sp
        if n in ("wzr", "xzr"):
            return bv(0)
        v = self.x[int(n[1:])]
        return zext(extract(v, 0, 32), 32) if n[0] == "w" else v

    def write_reg(self, n, v):
        if n == "sp":
            self.sp = v
        elif n not in ("wzr", "xzr"):
            if n.startswith("w"):
                v = zext(extract(v, 0, 32), 32)
            self.put(int(n[1:]), v)

    def step(self, choices):
        pc = self.pc
        i = self.ins[pc]
        self.pcs.append(pc)
        self.pc += 4
        a = i.operands
        op = i.mnemonic

        def reg(k):
            return self.reg(i, a[k].reg)

        def val(k):
            t = a[k]
            if t.type == ARM64_OP_IMM:
                v = bv(t.imm % (1 << 64))
            elif t.type == ARM64_OP_REG:
                v = self.get(reg(k))
            else:
                raise ValueError("unhandled operand")
            if t.shift.type not in (0, ARM64_SFT_LSL):
                raise ValueError("unsupported shift")
            return shl(v, t.shift.value) if t.shift.value else v

        def put(k, v):
            self.write_reg(reg(k), v)

        if op == "mov":
            put(0, val(1))
        elif op in ("add", "sub", "subs"):
            v = (add if op == "add" else sub)(val(1), val(2))
            if op == "subs":
                self.compare(val(1), val(2))
            put(0, v)
        elif op == "neg":
            put(0, sub(bv(0), val(1)))
        elif op == "lsr":
            put(0, f"(bvlshr {val(1)} {val(2)})")
        elif op == "cmp":
            self.compare(val(0), val(1))
        elif op == "csel":
            cond = i.op_str.rsplit(", ", 1)[-1]
            pred = {"eq": self.zero, "lo": f"(not {self.carry})"}[cond]
            put(0, f"(ite {pred} {val(1)} {val(2)})")
        elif op == "b":
            self.pc = a[0].imm
        elif op.startswith("b.") or op == "cbz":
            pred = (
                f"(= {val(0)} {bv(0)})"
                if op == "cbz"
                else {
                    "b.eq": self.zero,
                    "b.ne": f"(not {self.zero})",
                    "b.hs": self.carry,
                    "b.ls": f"(or {self.zero} (not {self.carry}))",
                }[op]
            )
            jump = next(choices)
            self.guard.append(pred if jump else f"(not {pred})")
            if jump:
                self.pc = a[-1].imm
        elif op == "ret":
            if a:
                raise ValueError("unexpected return register")
            self.pc = self.x[30]
        elif op in ("stp", "ldp", "ldr", "str", "ldrb"):
            j = 2 if op in ("ldp", "stp") else 1
            m = a[j]
            if m.type != ARM64_OP_MEM:
                raise ValueError("missing address")
            base = self.reg(i, m.mem.base)
            p = add(self.get(base), m.mem.disp % (1 << 64))
            if m.mem.index:
                if m.ext or m.shift.type not in (0, ARM64_SFT_LSL):
                    raise ValueError("unsupported index")
                p = add(p, shl(self.get(self.reg(i, m.mem.index)), m.shift.value))
            for k in range(j):
                size = 1 if op == "ldrb" else 4 if reg(k).startswith("w") else 8
                addr = add(p, k * size)
                if op.startswith("ld"):
                    put(k, zext(self.load(addr, size), 8 * size))
                else:
                    self.store(addr, size, val(k))
            if i.writeback:
                self.write_reg(base, add(p, val(j + 1)) if len(a) > j + 1 else p)
        else:
            raise ValueError(f"unsupported direct publish instruction {pc:#x} {op}")

    def trace(self, stop, branches):
        choices = iter(branches)
        self.step(choices)
        while self.pc != stop and self.pc in self.ins:
            if len(self.pcs) > 100:
                raise ValueError("unexpected publication loop")
            self.step(choices)
        if next(choices, None) is not None or (stop is not None and self.pc != stop):
            raise ValueError("cut did not reach its endpoint")
        return self
