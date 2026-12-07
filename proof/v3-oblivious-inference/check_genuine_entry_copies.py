"""Replay the authenticated framed client's two linked session-copy interiors."""
import argparse
import hashlib
import json
import re
from pathlib import Path
from types import SimpleNamespace

from check_genuine_frame import DIRECT_CLIENT
from check_genuine_request_count import arbitrary, require
from check_tokenizer_libc import implementations, symbol_map
from compare_stack_wipe import symbols
from check_recipient_slot_count import END, Image, Machine, substitute
from triton import EXCEPTION, Instruction, MemoryAccess

COPIES = ((0x98, 0x2c0, 283), (0x2b8, 0x90, 304))
FEATURES = (0xebe754, 0xebe648, 0xebe62d)
# Witnesses for the resolver's public loader feature words.
WITNESSES = {
    0xdc5990: (0x1000, 0, 0),
    0xdc49d0: (0, 0x10000, 0),
    0xdc5150: (0, 0x80010000, 0), 0xdc51c0: (0, 0x80010200, 0),
    0xdc59d0: (0x200, 0x80000000, 0), 0xdc5a40: (0x200, 0x80000200, 0),
    0xdc3ad0: (0x200, 0, 0), 0xdc3b40: (0x200, 0x200, 0),
    0xdc4250: (0x200, 0x800, 0), 0xdc42c0: (0x200, 0xa00, 0),
    0xdc6210: (0, 0, 0), 0xdc6280: (0, 0x200, 0), 0xdc6840: (0, 0, 2),
}
TUNING = (0xeb3708, 0xeb3718, 0xeb8ce0)
LOW, HIGH = 0xdc04c0, 0xdc7800
FRAME = 0x51007000


def dispatch(raw, words):
    m = Machine(raw)
    m.setreg("rsp", FRAME-8)
    m.put(FRAME-8, 8, END)
    for addr, size, value in zip(FEATURES, (4, 4, 1), words):
        m.put(addr, size, value)
    pc = LOW
    for _ in range(48):
        if pc == END:
            return m.get("rax")
        require(LOW <= pc < 0xdc05b6, "escaped IFUNC")
        pc = m.step(pc)
    raise ValueError("unterminated IFUNC")


def replay(raw, entry, copy, frame):
    src, dst, size = copy
    m = Machine(raw)
    for reg in ("rax", "rbx", "rcx", "rbp", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
                "cf", "of", "sf", "zf", "af", "pf"):
        m.cpu.symbolizeRegister(getattr(m.r, reg))
    arbitrary(m, frame, 0x400)
    payload = [m.mem(frame+src+i) for i in range(size)]
    for reg, value in (("rsp", frame-8), ("rsi", frame+src), ("rdi", frame+dst),
                       ("rdx", size), ("df", 0)):
        m.setreg(reg, value)
    continuation = (0xa79edc, 0xa7a017)[COPIES.index(copy)]
    m.put(frame-8, 8, continuation)
    for addr in TUNING:
        m.put(addr, 8, 0x8000)
    # One symbolic public frame for all ordinary canonical user addresses
    # with room for this stack frame and a distinct ELF/global region.
    cpu, ast = m.cpu, m.a
    frame_var = cpu.symbolizeRegister(m.r.rsp)
    base = ast.variable(frame_var)
    cpu.setConcreteVariableValue(frame_var, frame)
    valid = [ast.bvuge(base, ast.bv(0x1000000, 64)),
             ast.bvule(base, ast.bv(0x7ffffffff000, 64)),
             (base & 63) == 0]
    for reg, offset in (("rsp", -8), ("rsi", src), ("rdi", dst)):
        cpu.assignSymbolicExpressionToRegister(cpu.newSymbolicExpression(base+offset), getattr(m.r, reg))
    for addr in TUNING:
        var = cpu.symbolizeMemory(MemoryAccess(addr, 8))
        cpu.setConcreteVariableValue(var, 0x8000)
        valid.append(ast.bvuge(ast.variable(var), ast.bv(304, 64)))
    premise = ast.land(valid)
    pending = []

    def invariant(left, right):
        eq = left == right
        if eq.isSymbolized():
            pending.append(eq)
        else:
            require(eq.evaluate(), "concrete invariant failed")
        if len(pending) == 100:
            flush()

    def flush():
        if pending:
            joined = ast.land(pending) if len(pending) > 1 else pending[0]
            m.require(ast.lor([ast.lnot(premise), joined]), "public layout/tuning changes trace")
            pending.clear()

    vectors = {}
    trace = []
    pc = entry
    while pc != continuation:
        require(0xdc3ad0 <= pc < HIGH and len(trace) < 500, "escaped copy")
        m.setreg("rip", pc)
        ins = Instruction(pc, raw[pc:pc+15])
        m.cpu.disassembly(ins)
        asm = ins.getDisassembly()
        manual = []
        before_rsp = cpu.getRegisterAst(m.r.rsp)
        if asm.startswith(("vmovdqu64 ", "vmovdqa64 ")):
            a, b = ins.getOperands()
            load = "[" in asm.split(",")[1]
            reg, mem = (a, b) if load else (b, a)
            ea = ast.bv(mem.getDisplacement().getValue(), 64)
            for register, scale in ((mem.getBaseRegister(), 1),
                                    (mem.getIndexRegister(), mem.getScale().getValue())):
                if register.getName() != "unknown":
                    ea += cpu.getRegisterAst(register) * scale
            address = ea.evaluate()
            width = mem.getSize()
            if asm.startswith("vmovdqa64 "):
                invariant(ea & (width-1), 0)
            if load:
                vectors[reg.getName()] = [m.mem(address+i) for i in range(width)]
            else:
                value = vectors[reg.getName()]
                require(len(value) == width, "different transfer width")
                for i, byte in enumerate(value):
                    m.assign(address+i, byte)
            manual.append(("R" if load else "W", address, width, ea))
            next_pc = pc+ins.getSize()
        elif asm == "vzeroupper":
            next_pc = pc+ins.getSize()
            require(raw[next_pc] == 0xc3, "upper lanes live after clear")
        elif asm == "xtest":
            # XTEST on a caller outside a hardware transaction sets ZF.
            for flag in ("cf", "of", "sf", "af", "pf"):
                m.setreg(flag, 0)
            m.setreg("zf", 1)
            next_pc = pc+ins.getSize()
        else:
            require(m.cpu.processing(ins) == EXCEPTION.NO_FAULT, f"unsupported {pc:x} {asm}")
            rip = cpu.getRegisterAst(m.r.rip)
            next_pc = rip.evaluate()
            invariant(rip, next_pc)
        accesses = []
        for op, cells in (("R", ins.getLoadAccess()), ("W", ins.getStoreAccess())):
            for cell, _ in cells:
                address, width = cell.getAddress(), cell.getSize()
                manual.append((op, address, width, before_rsp if asm == "ret" else cell.getLeaAst()))
        for op, address, width, ea in manual:
            require(ea is not None, f"unmodeled address at {pc:x}")
            invariant(ea, address if address in TUNING else base+(address-frame))
            if address in TUNING:
                require(op == "R" and width == 8, "wrong tuning access")
                accesses.append((op, "global", address, width))
            else:
                rel = address-frame
                require((op == "R" and (src-16 <= rel and rel+width <= src+size+16 or
                                         rel == -8 and asm == "ret" and width == 8)) or
                        (op == "W" and dst <= rel and rel+width <= dst+size),
                        f"unexpected copy access at {pc:x}: {rel} {width}")
                accesses.append((op, "frame", rel, width))
        trace.append((pc, accesses))
        pc = next_pc
    invariant(cpu.getRegisterAst(m.r.rax), base+dst)
    invariant(cpu.getRegisterAst(m.r.rsp), base)
    flush()
    m.equal(frame+dst, payload, "incorrect session copy")
    return trace


def frame_alignment(image):
    # Both setup slices execute without a branch before the external CALL.
    # main aligns its stack independently of the incoming ABI alignment.
    prologue = bytes.fromhex("4883e4c04881ecc0040000")
    require(image.load(0xa79a4d, len(prologue), 5) == prologue, "different frame alignment")
    for pc, _, asm in image.code(0xa79a58, 0xa7a017):
        op, *rest = asm.split(None, 1)
        if op in {"ret", "pop", "push", "leave", "enter"} or (rest and re.match(r"rsp(?:,|$)", rest[0])):
            require(0xa79b4c <= pc <= 0xa79b5a, "unexpected frame adjustment")
    require(image.load(0xa79b4c, 15, 5).hex() == "488d65d85b415c415d415e415f5dc3",
            "different terminal stack restoration")


def arguments(image):
    require(image.irelative.get(0xeacaf8) == LOW, "different IFUNC relocation")
    for (start, site), (src, dst, size) in zip(
            ((0xa79ec1, 0xa79ed6), (0xa79ff9, 0xa7a011)), COPIES):
        raw = bytes(start) + image.load(start, site+6-start, 5) + bytes(15)
        m = Machine(raw)
        m.setreg("rsp", FRAME)
        m.put(0xeacaf8, 8, LOW)
        pc = start
        while pc < site:
            after = m.step(pc)
            require(pc < after <= site, "different copy setup")
            pc = after
        require(m.step(site) == LOW and m.get("rdi") == FRAME+dst and
                m.get("rsi") == FRAME+src and m.get("rdx") == size and
                m.get("rsp") == FRAME-8, "different session call")


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def run(image, trace_out):
    frame_alignment(image)
    arguments(image)
    symbols_ = SimpleNamespace(path=image.path, names=symbols(image.path))
    require(implementations(symbols_, "__new_memcpy_ifunc", symbol_map(image.path)) == WITNESSES.keys(),
            "additional resolver targets")
    raw = bytes(LOW) + image.load(LOW, HIGH-LOW, 5) + bytes(15)
    traces, counts = {}, {}
    for entry, words in WITNESSES.items():
        require(dispatch(raw, words) == entry, "wrong resolved implementation")
        pair, rows = [], []
        for copy in COPIES:
            trace = replay(raw, entry, copy, FRAME)
            repeated = sum(pc == 0xdc59ab for pc, _ in trace)
            require(repeated == (copy[-1] if entry == 0xdc5990 else 0), "wrong REP element count")
            pair.append(len(trace) - max(0, repeated-1))
            rows.append(trace)
        traces[hex(entry)] = rows
        counts[hex(entry)] = pair
    checksum = hashlib.sha256(encode(traces)).hexdigest()
    require(checksum == "70d931a91ee147f0508b8c726bfe2c089de76a44b2bfe1aac4315a775eee364e",
            "different ordered PCs, access sizes or addresses")
    changed_args = substitute(image, 0xa79ed2, b"\x1b", b"\x1c")
    require(raw[0xdc5310] == 1, "different vector store displacement")
    redundant_store = raw[:0xdc5310]+b"\x02"+raw[0xdc5311:]
    changed_trace = replay(redundant_store, 0xdc5150, COPIES[0], FRAME)
    original = traces["0xdc5150"][0]
    require([pc for pc, _ in changed_trace] == [pc for pc, _ in original] and
            changed_trace != original, "missed count-preserving redundant store shift")
    require(raw[0xdc533e] == 0xfc, "different tail store displacement")
    changed_store = raw[:0xdc533e]+b"\xfd"+raw[0xdc533f:]
    for check, expected in ((lambda: arguments(changed_args), "different session call"),
                            (lambda: replay(changed_store, 0xdc5150, COPIES[0], FRAME),
                             "incorrect session copy")):
        try:
            check()
        except ValueError as error:
            require(str(error) == expected, f"unexpected control rejection: {error}")
        else:
            raise ValueError("accepted a changed copy")
    print(json.dumps({"pc_and_address_sha256": checksum, "decoded_instructions": counts,
                      "negative_controls": ["caller width", "redundant store address", "tail store displacement"]}, indent=2))
    if trace_out:
        trace_out.write_bytes(encode(traces)+b"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    parser.add_argument("--trace-out", type=Path)
    args = parser.parse_args()
    require(hashlib.sha256(args.client.read_bytes()).hexdigest() == DIRECT_CLIENT, "wrong framed client")
    run(Image(args.client), args.trace_out)
