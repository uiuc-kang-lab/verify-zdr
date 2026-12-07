"""Relational dataflow check for the measured driver from round entry to cleanup."""
import argparse
from collections import deque
import hashlib
from pathlib import Path
import re
from typing import NamedTuple

from check_embedding import SERVICE
from check_sqrt import disassemble, output

ENTRY, EXIT = 0x4a17f, 0x4a2dd
STEP = 0x4a1f0


class RoundLayout(NamedTuple):
    entry: int
    first: int
    exit: int
    step: int
    operand: str
    counter: str


ORIGINAL = RoundLayout(ENTRY, 0x4a120, EXIT, STEP, "*0x57f8d2(%rip)", "rbp")

# A state is a set of register families, flags or stack words whose values
# may differ between two runs. Untracked state is common. Widths below a
# dword preserve the possible taint of the rest of the register.
FAMILIES = {
    **{r: reg for reg, names in [
        ("rax", "rax eax ax al"), ("rbx", "rbx ebx bx bl"),
        ("rcx", "rcx ecx cx cl"), ("rdx", "rdx edx dx dl"),
        ("rsi", "rsi esi si sil"), ("rdi", "rdi edi di dil"),
        ("rbp", "rbp ebp bp bpl"), ("rsp", "rsp esp sp spl"),
    ] for r in names.split()},
    **{f"r{i}{suffix}": f"r{i}" for i in range(8,16) for suffix in ("","d","w","b")},
}
STACK = re.compile(r"(0x[0-9a-f]+)\(%rsp\)")
REG = re.compile(r"%([a-z0-9]+)")
OPS = {"mov","movzbl","lea","and","or","xor","cmp","test","inc","neg","not",
       "sar","sbb","sete","setne","seto","nop"}


def register(operand):
    return FAMILIES[operand[1:]]


def public_address(operand, state):
    for reg in REG.findall(operand):
        if FAMILIES[reg] in state:
            raise ValueError("private address register " + operand)


def width(operand):
    name = operand[1:]
    if name == FAMILIES[name]:
        return 8
    if name.startswith("e") or name.endswith("d"):
        return 4
    if name.endswith(("l", "b")):
        return 1
    return 2


def stack_bytes(slot, size):
    offset = int(slot[1],16)
    if offset + size > 0x58:
        raise ValueError("access outside driver frame")
    return set(range(offset,offset+size))


def value(operand, state, size, counter):
    if operand.startswith("$"):
        return False
    if operand.startswith("%"):
        return register(operand) in state
    public_address(operand,state)
    slot = STACK.fullmatch(operand)
    if slot:
        return bool(stack_bytes(slot,size) & state)
    if operand not in ("(%r14)", "(%r14,%rcx,4)", f"(%rax,%{counter},4)"):
        raise ValueError("unclassified read " + operand)
    return True  # Every prompt ID and every logit can differ.


def assign(dst, secret, state, size):
    slot = STACK.fullmatch(dst)
    if slot:
        covered = stack_bytes(slot,size)
        if secret:
            state.update(covered)
        else:
            state.difference_update(covered)
        return
    elif REG.fullmatch(dst):
        name = register(dst)
        if dst[1:] != name and not (dst.startswith("%e") or dst.endswith("d")):
            secret |= name in state
    else:
        raise ValueError("unclassified destination " + dst)
    if secret:
        state.add(name)
    else:
        state.discard(name)


def successors(code, pc, state, layout):
    nxt, asm = code[pc]
    op, _, args = asm.partition(" ")
    args = args.strip()
    if op in ("je","jne","jmp"):
        if op != "jmp" and "flags" in state:
            raise ValueError(f"private branch at {pc:x}")
        dest = int(args.split()[0],16)
        return [dest] if op == "jmp" else [nxt,dest]
    if op == "call":
        if pc != layout.step or args.split()[0] != layout.operand or {"rdi","rdx","rcx"} & state:
            raise ValueError("unexpected call target or private buffer argument")
        # Abstract a normally returning decoder step with a private token.
        state.update(("rax","rcx","rdx","rsi","rdi","r8","r9","r10","r11","flags"))
        return [nxt]
    if op not in OPS:
        raise ValueError("unclassified instruction " + asm)
    if op == "nop":
        return [nxt]
    # Split AT&T operands at the comma outside the address expression.
    operands = re.split(r",(?![^()]*\))",args)
    dst = operands[-1]
    size = next((width(x) for x in operands if REG.fullmatch(x)),None)
    if op == "lea":
        secret = any(FAMILIES[r] in state for r in REG.findall(operands[0]))
    elif op in ("mov","movzbl"):
        secret = value(operands[0],state,size,layout.counter)
    elif op.startswith("set"):
        secret = "flags" in state
    else:
        secret = any([value(x,state,size,layout.counter) for x in operands])
        if op == "xor" and len(operands)==2 and operands[0]==dst:
            secret = False
        if op == "sbb":
            secret |= "flags" in state
        if op != "not":
            # INC preserves carry. The other tracked flags come from its result.
            secret_flags = secret or (op=="inc" and "flags" in state)
            if secret_flags:
                state.add("flags")
            else:
                state.discard("flags")
    if op not in ("cmp","test"):
        assign(dst,secret,state,size)
    return [nxt]


def check(binary):
    if hashlib.sha256(binary.read_bytes()).hexdigest() != SERVICE:
        raise ValueError("different service")
    _, _, code = disassemble(binary,"confined_inference9v3_decode8generate")
    if not re.search(r"^0*5c9ac8\s+\S+\s+R_X86_64_RELATIVE\s+46560$",output("readelf","-Wr",binary),re.M):
        raise ValueError("unrecognized decoder step relocation")
    return round_flow(code, ORIGINAL)


def round_flow(code, layout):
    # Start with only the public ABI state guaranteed at the initial entry:
    # stack base, round counter, logits pointer/length, and specific frame
    # slots for decoder and prompt bases. Treat all other values as private.
    secret = set(FAMILIES.values()) - {"rsp",layout.counter,"r14","r15"}
    secret.add("flags")
    secret.update(set(range(0x58)) - set(range(0x20,0x30)))
    checked = check_flow(code, secret, layout)
    for field, expected in ((layout.counter, "private branch"), ("r14", "private buffer argument"),
                            (0x23, "private address register")):
        try:
            check_flow(code, secret | {field}, layout)
        except ValueError as error:
            if expected not in str(error):
                raise
        else:
            raise ValueError("sensitivity control survived")
    return checked


def check_flow(code, secret, layout):
    states = {layout.entry:secret}
    queue = deque([layout.entry])
    while queue:
        pc = queue.popleft()
        state = states[pc].copy()
        for dest in successors(code,pc,state,layout):
            if dest == layout.exit:
                continue
            if not layout.first <= dest < layout.exit:
                raise ValueError("unexpected transfer")
            if dest not in states or not state <= states[dest]:
                states[dest] = states.get(dest,set()) | state
                queue.append(dest)
    return len(states)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    print(f"{check(cli.parse_args().service)} reachable driver instructions checked through both loop back edges")
