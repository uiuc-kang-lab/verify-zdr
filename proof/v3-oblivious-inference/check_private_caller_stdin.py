"""Prove the enrolled caller's input acquisition trace up to the request ABI."""
import argparse
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
from importlib.metadata import version
import json
from pathlib import Path
import subprocess

import triton
from triton import EXCEPTION, Instruction, MemoryAccess
from private_completion_hardware import pins
from check_recipient_slot_count import Image, Machine, prove


START, REQUEST = 0x18ec1b, 0x18daa0
STACK, HEAP, LOCK = 0x53000000, 0x51000000, 0x4e2900
READ, COPY = 0x60000000, 0x60001000  # Opaque external entries in the normalized image.
TRITON = "40a129c9507ffc82610689ac23ace9d78ced87b994a01dc440334998b5f17318"
VOLATILE = ("rax","rcx","rdx","rsi","rdi","r8","r9","r10","r11",
            "cf","of","sf","zf","af","pf", *(f"xmm{i}" for i in range(16)))


def require(ok, message):
    if not ok:
        raise ValueError(message)


@dataclass(frozen=True)
class Layout:
    start: int
    request: int
    after_request: int
    lock: int
    memcpy_got: int
    read_got: int
    stdin_methods: tuple
    read_call: int
    memcpy_call: int
    lock_slot: int = 0x60
    body: int = 0x100
    eof: int = 0x10
    arguments: tuple = (0x10,8,0x2c0,0x100)
    send_got: int = 0x4db9e0
    ready_return: int = 0x18f910


HISTORICAL = Layout(START,REQUEST,0x18ece2,LOCK,0x4daba0,0x4db110,
                    ((0x4dad70,0x4578d0),(0x4dad78,0x457a40)),0x4577c5,0x457779)
COOPERATIVE = Layout(0x18f915,0x18e790,0x18f9de,0x4e35e0,0x4db878,0x4dbe00,
                     ((0x4dba60,0x4585d0),(0x4dba68,0x458740)),0x4584c5,0x458479)


RESERVED = Layout(0x18fc0d,0x18e550,0x18fcdf,0x4e3ca0,0x4dbf38,0x4dc4c8,
                  ((0x4dc128,0x458c90),(0x4dc130,0x458e00)),0x458b85,0x458b39,
                  0x30,0xa0,0x2f0,(0x2f0,0x480,8,0xa0),0x4dc0a0,0x18fc08)


def caller_layout(ready, reserved=False):
    if reserved:
        from check_reserved_caller import CALLER
        return CALLER,RESERVED
    if ready:
        from caller_ready_control import enrollment
        return enrollment()["caller_sha256"],COOPERATIVE
    return pins()["caller"],HISTORICAL


def replay(path, *, native_copy=None, native_read=None, observe_pc=None, ready=False, reserved=False):
    pin,layout = caller_layout(ready,reserved)
    image = Image(path)
    require(sha256(image.data).hexdigest() == pin, "different enrolled caller")
    require(version("triton-library") == "1.0.0rc4" and
            sha256(Path(triton.__file__).read_bytes()).hexdigest() == TRITON, "different Triton")
    relocs = subprocess.check_output(["readelf", "-rW", path], text=True).splitlines()
    m = Machine(b"")
    cpu, ast = m.cpu, m.a
    for slot, target, name in ((layout.memcpy_got, COPY, "memcpy@GLIBC_2.14"),
                               (layout.read_got, READ, "read@GLIBC_2.2.5")):
        row, = [line.split() for line in relocs if line.startswith(f"{slot:016x} ")]
        require(row[2] == "R_X86_64_GLOB_DAT" and row[4] == name, "different external")
        m.put(slot, 8, target)
    for slot, target in layout.stdin_methods:
        require(image.relative[slot] == target, "different stdin method")
        m.put(slot, 8, target)

    def reg(name):
        return cpu.getRegisterAst(getattr(m.r, name))

    def setreg(name, value):
        cpu.assignSymbolicExpressionToRegister(cpu.newSymbolicExpression(value), getattr(m.r, name))

    def same(value, target):
        if isinstance(target, int):
            target = ast.bv(target, value.getBitvectorSize())
        prove(m, value, target)

    for name in (*VOLATILE,"rbx","rbp","r12","r13","r14","r15"):
        cpu.symbolizeRegister(getattr(m.r, name))
    frame_var = cpu.symbolizeRegister(m.r.rsp)
    cpu.setConcreteVariableValue(frame_var, STACK)
    frame = ast.variable(frame_var)
    m.put(STACK+layout.lock_slot, 8, layout.lock)
    m.put(layout.lock+8, 8, HEAP)
    heap_var = cpu.symbolizeMemory(MemoryAccess(layout.lock+8, 8))
    cpu.setConcreteVariableValue(heap_var, HEAP)
    heap = ast.variable(heap_var)
    m.put(layout.lock+16, 8, 8192)
    m.put(layout.lock+24, 8, 0)
    m.put(layout.lock+32, 8, 0)
    prefix = [m.arbitrary(STACK+layout.body+i) for i in range(64)]
    origins = []
    external = []

    allowed_slots = {layout.memcpy_got,layout.read_got,*[slot for slot,_ in layout.stdin_methods]}

    def location(address, width):
        if STACK-0x100 <= address and address+width <= STACK+0x400:
            return "stack", address-STACK, frame+(address-STACK)
        if HEAP <= address and address+width <= HEAP+8192:
            return "stdin-buffer", address-HEAP, heap+(address-HEAP)
        require((layout.lock <= address and address+width <= layout.lock+40) or
                address in allowed_slots, "unexpected ELF data access")
        return "elf", address, ast.bv(address,64)

    rows = []
    pc = layout.start
    while pc != layout.request:
        require(len(rows) < 512, "unterminated stdin read")
        m.setreg("rip", pc)
        before = reg("rsp")
        ins = Instruction(pc, image.load(pc, 15, 5))
        require(cpu.processing(ins) == EXCEPTION.NO_FAULT, f"unsupported opcode at {pc:x}")
        mnemonic = ins.getDisassembly().split()[0]
        accesses = []
        for mode, cells in (("R",ins.getLoadAccess()), ("W",ins.getStoreAccess())):
            for cell, _ in cells:
                address, width = cell.getAddress(), cell.getSize()
                ea = cell.getLeaAst()
                if ea is None:
                    if mnemonic in ("call","push") and mode == "W":
                        ea = before-8
                    elif mnemonic in ("ret","pop") and mode == "R":
                        ea = before
                    else:
                        raise ValueError(f"unmodeled effective address at {pc:x}")
                area, offset, expected = location(address,width)
                same(ea, expected)
                accesses.append((mode, area, offset, width))
        rows.append((pc, accesses))
        if observe_pc:
            observe_pc(pc)
        caller_pc = pc
        pc = m.get("rip")
        if pc not in (READ, COPY):
            continue
        # The checked register/length operands are the external memory footprint
        # contract. Internal instructions of libc are outside this trace.
        call = len(external)
        if pc == READ:
            require(call in (0,2) and caller_pc == layout.read_call, "unexpected read")
            same(reg("rdi"), 0)
            same(reg("rsi"), heap)
            same(reg("rdx"), 8192)
            count = 65 if call == 0 else 0
            external.append(("read", "stdin-buffer", 8192, count))
            if native_read is not None:
                pc, received = native_read(m, frame, heap, count)
                require(pc == caller_pc+ins.getSize(), "wrong native read continuation")
                same(reg("rax"), count)
                if count:
                    require(len(received) == count, "wrong native read extent")
                    origins = received
                continue
            if count:
                origins = [m.arbitrary(HEAP+i) for i in range(count)]
            returned = ast.bv(count,64)
        else:
            require(call in (1,3) and caller_pc == layout.memcpy_call, "unexpected memcpy")
            count, offset = (65,layout.body+64) if call == 1 else (0,layout.eof)
            same(reg("rdi"), frame+offset)
            same(reg("rsi"), heap)
            same(reg("rdx"), count)
            external.append(("memcpy", "stdin-buffer", "stack", offset, count))
            if native_copy is not None:
                pc = native_copy(m, frame, heap, offset, count)
                require(pc == caller_pc+ins.getSize(), "wrong native memcpy continuation")
                same(reg("rax"), frame+offset)
                continue
            for i in range(count):
                m.assign(STACK+offset+i, m.mem(HEAP+i))
            returned = frame+offset
        sp = reg("rsp")
        same(sp, frame+(sp.evaluate()-STACK))
        pc = m.fixed(m.mem(sp.evaluate(), 8))
        require(pc == caller_pc+ins.getSize(), "wrong external call continuation")
        setreg("rsp",sp+8)
        for name in VOLATILE:
            cpu.symbolizeRegister(getattr(m.r, name))
        setreg("rax", returned)

    require(len(external) == 4 and len(origins) == 65, "incomplete input path")
    for name,offset in zip(("rdi","rsi","rdx","rcx","rsp"),(*layout.arguments,-8)):
        same(reg(name), frame+offset)
    same(m.mem(STACK-8,8), layout.after_request)
    m.equal(STACK+layout.body, prefix+origins, "request did not preserve the 129 bytes")
    counts = Counter(mode for _, accesses in rows for mode, *_ in accesses)
    return dict(caller_sha256=pin, triton_sha256=TRITON,
                entry=layout.start, request_entry=layout.request, caller_instructions=len(rows),
                native_loads=counts["R"], native_stores=counts["W"], external_calls=external,
                pc_and_address_sha256=sha256(json.dumps(rows,separators=(",",":")).encode()).hexdigest())


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("caller", type=Path)
    result = json.loads(json.dumps(replay(cli.parse_args().caller)))
    receipt = Path(__file__).with_name("private-caller-stdin.json")
    require(result == json.loads(receipt.read_bytes()), "different PC, address, or external trace")
    print(json.dumps(result, indent=2))
