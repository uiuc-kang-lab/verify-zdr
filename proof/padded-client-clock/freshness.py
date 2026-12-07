"""Check the measured caller from its saved clock sample to certificate verification."""
from response_loops import Slice

START = 0x39AC34
PATH = 0x39EDA8
PARSER_ERROR = 0x39AF60
TIME_ERROR = 0x39AF48
COMPARE = 0x39ACD8
PASS = 0x39AD04
CALLS = {0x55E5F8: 0x39AC44, 0x55C204: 0x39AC68}


def run(raw, case):
    s = Slice(raw, START)
    a = s.a
    frame = s.region("approval_frame", 0x55000000, 0x2c0).pointer
    s.reg(s.r.sp, frame)
    seconds = s.symbol("clock_second", (1 << 63) - 1 if case == "invalid_clock_or_zero_timestamp" else 1000)
    stamp = s.symbol("parsed_timestamp", 1 if case == "outside_window" else 1000000)
    s.reg(s.r.x27, seconds)
    s.domain.append(a.bvule(seconds, s.bv((1 << 63) - 1)))
    representable = a.land([a.distinct(stamp, s.bv(0)), a.bvule(seconds, s.bv(((1 << 64) - 1) // 1000))])
    if case == "invalid_clock_or_zero_timestamp":
        s.domain.append(a.lnot(representable))
    elif case == "admitted":
        s.domain.append(representable)
    returns = []
    while True:
        pc = s.word("pc").evaluate()
        if pc in (COMPARE, PARSER_ERROR, TIME_ERROR):
            break
        if pc in CALLS:
            answer = frame + s.bv(0x160)
            s.add("parser writes its actual caller destination", s.word("x8"), answer)
            s.add("parser return address", s.word("x30"), CALLS[pc])
            s.havoc("parser_" + hex(pc))
            s.reg(s.r.pc, s.bv(CALLS[pc]))
            # Successful payload and envelope fields may have arbitrary values.
            for off in range(0, 0xe0, 8):
                s.mem(answer.evaluate() + off, s.symbol(f"field_{pc:x}_{off}", 17))
            disc = s.symbol(f"parser_result_{pc:x}", 17)
            bad = 0 if pc == 0x55E5F8 else (1 << 64) - 1
            failing = case == ("envelope_error" if pc == 0x55E5F8 else "payload_error")
            if failing:
                disc = s.bv(bad)
            else:
                s.domain.append(a.distinct(disc, s.bv(bad)))
            s.mem(answer.evaluate(), disc)
            if pc == 0x55C204:
                s.mem(answer.evaluate() + 0x28, stamp)
            returns.append(hex(pc))
            continue
        if not START <= pc <= 0x39ad24 or len(s.steps) > 70:
            raise ValueError("unexpected clock handoff path")
        ins = s.step(pc, {*(f"x{i}" for i in range(31)), "q0", "q1", "q2", "q3", "n", "z", "c", "v"})
        for access, _ in [*ins.getLoadAccess(), *ins.getStoreAccess()]:
            off = access.getAddress() - frame.evaluate()
            if off < 0 or off + access.getSize() > 0x2c0:
                raise ValueError("access outside approval frame")
            s.add("caller frame address", access.getLeaAst(), frame + s.bv(off))
    target = COMPARE if case == "admitted" else PARSER_ERROR if case.endswith("_error") else TIME_ERROR
    s.add("timestamp and overflow decision", s.word("pc"), target)
    if case == "admitted":
        s.add("parsed timestamp milliseconds", s.word("x8"), stamp)
        s.add("milliseconds from sampled second", s.word("x9"), seconds * s.bv(1000))
        s.add("saved seconds", s.word("x27"), seconds)
        s.add("future threshold", s.word("x11"), 30001)
    s.discharged()
    return dict(next_pc=hex(target), parser_calls=returns, instructions=len(s.steps), obligations=len(s.claims))


def distance(raw):
    s = Slice(raw, COMPARE)
    a = s.a
    stamp = s.symbol("timestamp", 1000)
    now = s.symbol("now_ms", 1000)
    seconds = s.word("x27")
    s.reg(s.r.x8, stamp)
    s.reg(s.r.x9, now)
    s.reg(s.r.x11, s.bv(30001))
    s.domain.append(a.equal(s.word("sp") & s.bv(15), s.bv(0)))
    for pc in range(COMPARE, PASS, 4):
        ins = s.step(pc, {"x8", "x10", "x11", "x12", "n", "z", "c", "v"})
        if ins.getLoadAccess() or ins.getStoreAccess():
            raise ValueError("unexpected memory operation in distance comparison")
    t, n = a.zx(1, stamp), a.zx(1, now)
    valid = a.land([a.bvule(t, n + s.bv(30000, 65)), a.bvule(n, t + s.bv(300000, 65))])
    s.add("exact time window", s.word("pc"), a.ite(valid, s.bv(PASS), s.bv(TIME_ERROR)))
    s.add("sample remains in X27", s.word("x27"), seconds)
    s.discharged()
    return dict(instructions=len(s.steps), obligations=len(s.claims))


def handoff(raw):
    s = Slice(raw, PASS)
    frame = s.region("approval_frame", 0x55000000, 0x2c0).pointer
    s.reg(s.r.sp, frame)
    seconds = s.symbol("saved_second", 1000)
    s.reg(s.r.x27, seconds)
    for pc in range(PASS, 0x39ad28, 4):
        ins = s.step(pc, {"x0", "x1", "x2", "x3", "x4", "x5", "x6", "x8", "x30"})
        for access, _ in ins.getLoadAccess():
            off = access.getAddress() - frame.evaluate()
            if off < 0 or off + access.getSize() > 0x2c0:
                raise ValueError("handoff read outside frame")
            s.add("handoff load address", access.getLeaAst(), frame + s.bv(off))
        if ins.getStoreAccess():
            raise ValueError("unexpected handoff store")
    s.add("certificate routine entry", s.word("pc"), PATH)
    s.add("certificate time operand", s.word("x6"), seconds)
    s.discharged()
    return dict(next_pc=hex(PATH), instructions=len(s.steps), obligations=len(s.claims))


def root_prefix(raw):
    """Check X6 preservation on every edge up to the saved-time block or a rejection."""
    from capstone import Cs, CS_ARCH_ARM64, CS_MODE_ARM
    from capstone.arm64 import ARM64_OP_IMM

    decoder = Cs(CS_ARCH_ARM64, CS_MODE_ARM)
    decoder.detail = True
    s = Slice(raw, PATH)
    save = 0x39ee1c
    exits = {save, 0x39ee68, 0x39ee6c, 0x39ee70}
    todo, seen, reached = [PATH], set(), set()
    while todo:
        pc = todo.pop()
        if pc in exits:
            reached.add(pc)
            continue
        if pc in seen:
            continue
        if not PATH <= pc < save or pc % 4:
            raise ValueError("root comparison escaped its checked prefix")
        seen.add(pc)
        [ins] = decoder.disasm(s.static(pc, 4, 5), pc)
        _, writes = ins.regs_access()
        if any(ins.reg_name(r) in ("x6", "w6") for r in writes):
            raise ValueError("root comparison changed certificate time")
        if ins.mnemonic in ("b", "b.ls", "b.ne", "cbz"):
            target = ins.operands[-1]
            if target.type != ARM64_OP_IMM:
                raise ValueError("unresolved root comparison edge")
            todo.append(target.imm)
        elif ins.mnemonic not in ("mov", "sub", "ldr", "strb", "ldrb", "cmp", "subs", "stp"):
            raise ValueError("unexpected root comparison operation")
        if ins.mnemonic != "b":
            todo.append(pc + 4)
    if reached != exits:
        raise ValueError("changed root comparison exits")
    return {"instructions": len(seen), "save_block": hex(save), "retained_register": "X6"}
