"""Carry the 288-byte finished handshake channel into the worker's service invocation."""

from capstone.arm64 import ARM64_OP_IMM
from chat_format_cuts import bank, le, same, stores
from check_response_record import ResponseTrace
from first_max_machine import app, bv, eq, join
from kv_lifetime_machine import register, require
from prefill_machine import Stack, narrow, plus

WORK = 0xB05778
FINISH = 0xB0E8B8
COPY = 0xB8D220
MASK = (1 << 64) - 1
SRC, DST, SIZE = 0x448, 0x570, 288


def channel_copy(program):
    # Frame addresses carry their offsets from an arbitrary aligned, nonwrapping
    # worker stack. Each source byte is an independent symbol named by its offset.
    x = [f"x{i}" for i in range(31)]
    x[:3] = [Stack(DST), Stack(SRC), SIZE]
    original = list(x)
    memory = {}
    reads = set()
    pc = COPY
    c = z = None
    steps = 0

    def index(ins, operand):
        reg = register(ins, operand)
        require(reg.startswith("x") and reg != "xzr", "unexpected copy register")
        return int(reg[1:])

    def value(ins, operand):
        return operand.imm if operand.type == ARM64_OP_IMM else x[index(ins, operand)]

    while pc != "x30":
        require(pc in program and steps < 200, "invalid channel-copy route")
        ins = program[pc]
        op, ops = ins.mnemonic, ins.operands
        pc += 4
        steps += 1

        if op in ("add", "sub", "subs"):
            a, b = value(ins, ops[1]), value(ins, ops[2])
            delta = b if op == "add" else -b
            if op == "subs":
                c, z = a >= b, a == b
            x[index(ins, ops[0])] = (
                Stack(a.offset + delta) if isinstance(a, Stack) else (a + delta) & MASK
            )
        elif op == "and":
            a, b = value(ins, ops[1]), value(ins, ops[2])
            require(
                isinstance(a, Stack) and (b & MASK) in (15, MASK - 15),
                "unknown alignment mask",
            )
            x[index(ins, ops[0])] = (
                a.offset % 16 if b == 15 else Stack(a.offset // 16 * 16)
            )
        elif op == "cmp":
            a, b = value(ins, ops[0]), value(ins, ops[1])
            c, z = a >= b, a == b
        elif op in ("b.hi", "b.ls"):
            require(c is not None, "undefined copy condition")
            if (c and not z) == (op == "b.hi"):
                pc = ops[0].imm
        elif op in ("ldp", "stp"):
            m = ops[2].mem
            reg = ins.reg_name(m.base)
            require(reg.startswith("x") and not m.index, "unsupported pair")
            base = int(reg[1:])
            a = x[base]
            require(isinstance(a, Stack), "pair outside stack frame")
            off = a.offset + m.disp
            for i in (0, 1):
                start = off + 8 * i
                if op == "ldp":
                    require(
                        SRC <= start and start + 8 <= SRC + SIZE,
                        "load outside complete channel",
                    )
                    x[index(ins, ops[i])] = tuple(range(start, start + 8))
                    reads.update(x[index(ins, ops[i])])
                else:
                    require(
                        DST <= start and start + 8 <= DST + SIZE,
                        "store outside channel destination",
                    )
                    memory.update(
                        zip(range(start, start + 8), x[index(ins, ops[i])], strict=True)
                    )
            if ins.writeback:
                x[base] = Stack(off)
        elif op == "ret":
            pc = x[30]
        else:
            raise ValueError(
                f"unknown channel memcpy instruction {ins.address:#x} {op}"
            )
    require(
        x[0] == original[0] and x[19:] == original[19:], "nonvolatile changed in copy"
    )
    require(reads == set(range(SRC, SRC + SIZE)), "unexpected source read footprint")
    return memory, steps


class WorkerTrace(ResponseTrace):
    def run(self, stops, choices=()):
        ins = self.program[self.pc]
        if ins.mnemonic == "bics":
            require(ins.op_str == "wzr, w8, w0", "unrecognized frame status test")
            tested = app("bvand", self.get("w8"), app("bvnot", self.get("w0")))
            self.flags["ne"] = app("distinct", tested, bv(0, 32))
            self.pc += 4
            return self
        return super().run(stops, choices)


def handoff(programs, names, save):
    p = programs["worker"]
    names.update(
        (
            "stage",
            "write_status",
            "first_length",
            "reply_ptr",
            "transport_io",
            "incoming",
            "max_request",
            "max_response",
        )
    )

    def init(pc):
        t = WorkerTrace(p, pc)
        t.sp = Stack(0)
        t.x[29] = Stack(0x820)
        return t

    finish = init(0xB05C14)
    finish.x[25] = "first_length"
    finish.path({FINISH})
    save(
        "worker_finish",
        finish,
        "true",
        "true",
        state=bank(
            finish,
            {
                0: Stack(0x570),
                1: Stack(0x3E0),
                2: "first_length",
                3: Stack(0x410),
                8: Stack(SRC),
                30: bv(0xB05C2C),
            },
        ),
    )
    completed = init(0xB05C2C)
    completed.store(Stack(0x563), 8, narrow("stage", 8))
    success = app("distinct", narrow("stage", 8), bv(2, 8))
    rejected = completed.at(completed.pc).path({0xB05AAC})
    save(
        "finish_rejected",
        rejected,
        "true",
        app("not", success),
        failure=bank(rejected, {0: bv(4)}),
        no_writes=stores(rejected, []),
    )
    copying = completed.at(completed.pc).path({COPY}, [0xB05C34])
    save(
        "copy_success_channel",
        copying,
        "true",
        success,
        full=bank(
            copying, {0: Stack(DST), 1: Stack(SRC), 2: bv(SIZE), 30: bv(0xB05C50)}
        ),
    )
    # The handshake send and the subsequent read receive disjoint stack or
    # heap borrows; they retain the channel under their ordinary callee frames.
    send = init(0xB05C50)
    send.store(Stack(0x138), 64, "transport_io")
    send.store(Stack(0x568), 32, narrow("max_request", 32))
    send.store(Stack(0x56C), 32, narrow("max_response", 32))
    send = send.at(send.pc).path({0xB06554})
    save(
        "second_packet",
        send,
        "true",
        "true",
        abi=bank(
            send,
            {
                0: "transport_io",
                1: Stack(0x410),
                2: bv(48),
                3: bv(48),
                30: bv(0xB05C6C),
            },
        ),
    )
    after_send = send.at(0xB05C6C)
    after_send.x[0] = "write_status"
    passed = eq(narrow("write_status", 8), bv(255, 8))
    failed = after_send.at(after_send.pc).path({0xB05D3C}, [0xB05C74])
    save(
        "handshake_write_error",
        failed,
        "true",
        app("not", passed),
        preserved=bank(failed, {0: "write_status"}),
    )
    read = after_send.at(after_send.pc).path({0xB05C78})
    save("handshake_write_ok", read, "true", passed, unchanged=stores(read, []))
    read = read.at(read.pc)
    read.store(Stack(0x38), 64, "incoming")
    read = read.at(read.pc).path({0xB06440})
    save(
        "next_request",
        read,
        "true",
        "true",
        abi=bank(
            read,
            {
                0: Stack(SRC),
                1: "transport_io",
                2: "incoming",
                3: bv(61466),
                4: bv(61466),
                30: bv(0xB05C90),
            },
        ),
    )
    before = read.at(0xB05C90)
    before.store(Stack(SRC), 8, narrow("stage", 8))
    before.store(Stack(SRC + 8), 64, "n")
    before.store(Stack(48), 64, "handler")
    before.store(Stack(56), 64, "incoming")
    before.x[21], before.x[22], before.x[23] = "packet", "reply_ptr", "cipherout"
    t = before.at(before.pc).path({0xB0E054}, [0xB05C94, 0xB05CB4])
    tag = eq(app("bvand", narrow("stage", 8), bv(1, 8)), bv(0, 8))
    save(
        "serve_with_finished_channel",
        t,
        "true",
        join(tag, le(bv(25), "n"), le("n", bv(16417))),
        args=bank(
            t,
            {
                0: Stack(0x7EC),
                1: Stack(DST),
                2: "handler",
                3: "incoming",
                4: "n",
                5: "packet",
                6: plus("n", -16),
                7: "reply_ptr",
                8: Stack(SRC),
                30: bv(0xB05CF8),
            },
        ),
        stack_arguments=same(
            (t.read(Stack(0x7EC), 32), bv(0, 32)),
            (t.read(Stack(0), 64), bv(61450)),
            (t.read(Stack(8), 64), "cipherout"),
            (t.read(Stack(16), 64), bv(61466)),
            (
                t.read(Stack(24), 64),
                app("(_ zero_extend 32)", narrow("max_request", 32)),
            ),
            (
                t.read(Stack(32), 64),
                app("(_ zero_extend 32)", narrow("max_response", 32)),
            ),
        ),
        unchanged=stores(t, []),
    )
