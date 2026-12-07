"""Reconstruct the enrolled qualification origin's client input from the public selector."""
import argparse
from hashlib import sha256
from pathlib import Path

from check_recipient_client_role import symbols
from check_recipient_completion_order import Routine, require
from check_recipient_slot_count import Image, SERVICE_BOUND, STACK, machine
from triton import EXCEPTION, Instruction

ENTRY = 0x1a3460
CONSTRUCTED = 0x1a35e5
PIPE_SUCCESS = 0x1a3fb0
WRITE = 0x1a3fd8


def fixture(selector):
    if selector == 0:
        return bytes([64]) + b"What is 2 + 2?".ljust(64, b" ")
    if selector == 1:
        return bytes([65]) + b"x" * 64
    raise ValueError("unsupported public selector")


def reconstruct(image, selector):
    m = machine(image, ENTRY, ENTRY + image.sizes[ENTRY])
    for name in ("rax", "rbx", "rcx", "rdx", "rdi", "rbp", "r8", "r9",
                 "r10", "r11", "r12", "r13", "r14", "r15", "xmm0", "xmm1", "xmm2"):
        m.cpu.symbolizeRegister(getattr(m.r, name))
    m.setreg("rsi", selector)
    defined = set()
    pc = ENTRY
    length = 0
    while pc != CONSTRUCTED:
        require(ENTRY <= pc < CONSTRUCTED and length < 100, "unexpected constructor path")
        m.setreg("rip", pc)
        ins = Instruction(pc, m.raw[pc:pc + 15])
        require(m.cpu.processing(ins) == EXCEPTION.NO_FAULT, "unsupported fixture instruction")
        for cell, _ in ins.getLoadAccess():
            addr = m.fixed(cell.getLeaAst()) if cell.getLeaAst() is not None else cell.getAddress()
            if not all(i in defined for i in range(addr, addr + cell.getSize())):
                image.load(addr, cell.getSize(), 4)  # only immutable ELF data may supply it
        for cell, _ in ins.getStoreAccess():
            addr = m.fixed(cell.getLeaAst()) if cell.getLeaAst() is not None else cell.getAddress()
            require(STACK - 0x4000 <= addr <= STACK - cell.getSize(), "unexpected store")
            defined.update(range(addr, addr + cell.getSize()))
        pc = m.get("rip")
        length += 1
    base = m.get("rsp") + 0x14f
    require(all(base + i in defined for i in range(65)), "incompletely initialized fixture")
    result = bytes(m.fixed(m.mem(base + i)) for i in range(65))
    require(result == fixture(selector), "compiled input differs from public reconstruction")
    return length


def check(origin):
    image = Image(origin)
    require(sha256(image.data).hexdigest() == SERVICE_BOUND, "unexpected origin ELF")
    names = symbols(origin)
    body = Routine(origin, *names["v3_recipient_origin::pipeline::acquire"])
    write = names["<std::fs::File as core::io::write::Write>::write_all"][0]
    require(body.entry == ENTRY and body.reaches(ENTRY, WRITE), "unreachable client input writer")
    for pc, op, arg in [
        (CONSTRUCTED, "lea", ""), (PIPE_SUCCESS, "mov", "0x2d4(%rsp),%eax"),
        (0x1a3fbb, "mov", "0x2d8(%rsp),%eax"), (0x1a3fc2, "mov", "%eax,0x1c(%rsp)"),
        (0x1a3fc6, "lea", "0x1c(%rsp),%rdi"), (0x1a3fcb, "lea", "0x14f(%rsp),%rsi"),
        (0x1a3fd3, "mov", "$0x41,%edx"), (WRITE, "call", f"{write:x} ")]:
        body.instruction(pc - ENTRY, op, arg)
        require(not body.reaches(ENTRY, WRITE, pc), "constructor or write argument bypass")
    return [reconstruct(image, selector) for selector in (0, 1)]


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("origin", type=Path)
    args = cli.parse_args()
    print("public fixture constructor PCs (selector 0, selector 1):", check(args.origin))
