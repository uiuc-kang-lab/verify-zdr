"""Additional native integer operations used by chat and the streaming decode driver."""

import json

from capstone.arm64 import ARM64_EXT_UXTW, ARM64_OP_IMM, ARM64_OP_MEM, ARM64_SFT_LSL
from check_decoder import HERE
from first_max_machine import app, bv, eq, join
from kv_lifetime_machine import register, require
from prefill_machine import Stack, Trace, bits, plus, widen

CHAT, GEN, DECODE, PUSH = 0xB0B57C, 0xB0DD10, 0xB3F940, 0xB3D81C
FORMAT, UTF, ENCODE = 0xB3C980, 0xB3C408, 0xB3C460


class TextTrace(Trace):
    def external_return(self, address):
        # Unknown caller-saved registers, NZCV. Stack, nonvolatile registers and
        # unaliased caller-owned memory retain their values on a normal return.
        target = self.at(address)
        for reg in (*range(19), 30):
            symbol = f"ret_{address:x}_{reg}"
            target.fresh.add(symbol)
            target.x[reg] = symbol
        return target

    def walk(self, stops, choices=()):
        decisions = iter(choices)
        seen = set()
        while not seen or self.pc not in stops:
            require(self.pc not in seen, "unexpected text control-flow cycle")
            pc = self.pc
            seen.add(pc)
            ins = self.program[pc]
            op, ops = ins.mnemonic, ins.operands
            r = lambda j, ins=ins, ops=ops: register(ins, ops[j])
            if op in ("ldrb", "ldurb", "strh"):
                m = ops[1]
                require(
                    m.type == ARM64_OP_MEM
                    and not m.mem.index
                    and (
                        not ins.writeback
                        or op == "ldrb"
                        and len(ops) == 3
                        and ops[2].type == ARM64_OP_IMM
                    ),
                    "unexpected narrow memory addressing",
                )
                base = ins.reg_name(m.mem.base)
                p = plus(
                    self.get({"fp": "x29", "lr": "x30"}.get(base, base)), m.mem.disp
                )
                if op == "strh":
                    self.store(p, 16, app("(_ extract 15 0)", self.get(r(0))))
                else:
                    self.put(r(0), app("(_ zero_extend 24)", self.read(p, 8)))
                if ins.writeback:
                    self.put(base, plus(p, ops[2].imm))
                self.pc += 4
            elif op == "adrp":
                self.put(r(0), bv(ops[1].imm))
                self.pc += 4
            elif op == "sub" and ops[2].type == ARM64_OP_IMM and ops[2].shift.value:
                require(
                    ops[2].shift.type == ARM64_SFT_LSL, "unexpected immediate extension"
                )
                width = 32 if r(0).startswith("w") else 64
                self.put(
                    r(0),
                    app(
                        "bvsub",
                        self.get(r(1)),
                        bv(ops[2].imm << ops[2].shift.value, width),
                    ),
                )
                self.pc += 4
            elif op == "add" and ops[2].ext:
                require(
                    ops[2].ext == ARM64_EXT_UXTW
                    and r(2).startswith("w")
                    and ops[2].shift.type in (0, ARM64_SFT_LSL),
                    "unexpected extended addition",
                )
                off = app("bvshl", widen(self.get(r(2)), 32), bv(ops[2].shift.value))
                self.put(r(0), app("bvadd", bits(self.get(r(1))), off))
                self.pc += 4
            elif op == "neg":
                self.put(r(0), app("bvneg", self.get(r(1))))
                self.pc += 4
            elif op == "orr":
                v = (
                    bv(ops[2].imm)
                    if ops[2].type == ARM64_OP_IMM
                    else bits(self.get(r(2)))
                )
                self.put(r(0), app("bvor", bits(self.get(r(1))), v))
                self.pc += 4
            elif op == "csel":
                flag = ins.op_str.rsplit(", ", 1)[1]
                self.put(
                    r(0),
                    app(
                        "ite",
                        self.flags[flag],
                        bits(self.get(r(1))),
                        bits(self.get(r(2))),
                    ),
                )
                self.pc += 4
            elif op == "adds":
                require(
                    r(0).startswith("x") and ops[2].type != ARM64_OP_IMM,
                    "unexpected ADDS form",
                )
                a, b = self.get(r(1)), self.get(r(2))
                result = app("bvadd", a, b)
                self.put(r(0), result)
                carry = app("bvult", result, a)
                self.flags = {
                    "hs": carry,
                    "lo": app("not", carry),
                    "eq": eq(result, bv(0)),
                }
                self.pc += 4
            else:
                branch = op.startswith("b.") or op in ("cbz", "cbnz", "tbz", "tbnz")
                successors = {pc + 4}
                if branch or op == "b":
                    successors.add(ops[-1].imm)
                if op == "bl" and ops[0].imm in stops:
                    successors.add(ops[0].imm)
                if op == "ret":
                    successors.add(None)
                super().run(successors, (next(decisions),) if branch else ())
                if op in ("cmp", "subs"):
                    self.flags["lo"] = app("not", self.flags["hs"])
                    self.flags["ls"] = app("not", self.flags["hi"])
        require(next(decisions, None) is None, "extra text branch decision")
        return self


def store_list(trace, expected):
    writes = [(p, n, v) for p, n, v in trace.stores if not isinstance(p, Stack)]
    if len(writes) != len(expected):
        return "false"
    return join(
        *(
            join(eq(bits(p), bits(q)), eq(v, w)) if n == m else "false"
            for (p, n, v), (q, m, w) in zip(writes, expected)
        )
    )


def call_arguments(t, expected):
    if len(t.calls) != len(expected):
        return "false"
    return join(
        *(
            join(*(eq(bits(x), bits(y)) for x, y in zip(args, want)))
            if target == callee
            else "false"
            for (target, args, _), (callee, want) in zip(t.calls, expected)
        )
    )


def bv_min(a, b):
    return app("ite", app("bvult", a, b), a, b)


def layouts():
    table = json.loads((HERE / "text-decode-layout.json").read_text())
    table["chat_bounded"] = json.loads((HERE / "kv-lifetime-layout.json").read_text())[
        "chat_bounded"
    ]
    table["generate"] = json.loads((HERE / "first-max-layout.json").read_text())[
        "generate"
    ]
    return table
