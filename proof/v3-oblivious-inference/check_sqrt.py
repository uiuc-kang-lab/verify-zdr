"""Check x86 architectural control flow and data addresses in the emitted V3 sqrt."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess


def output(*args):
    return subprocess.check_output(args, text=True)


def disassemble(binary, suffix, *, kind_expected="T"):
    symbols = [line.split() for line in output("nm", "-S", binary).splitlines()
               if line.endswith(suffix)]
    (address, size, kind, _), = symbols
    start, end = int(address, 16), int(address, 16) + int(size, 16)
    if kind != kind_expected:
        raise ValueError("expected a text function")
    asm = output("objdump", "-dw", f"--start-address={start}", f"--stop-address={end}", binary)
    instructions = {}
    cursor = start
    for line in asm.splitlines():
        fields = line.strip().split("\t")
        if len(fields) != 3:
            continue
        pc = int(fields[0].rstrip(":"), 16)
        raw = bytes.fromhex(fields[1])
        if pc != cursor:
            raise ValueError("non-contiguous disassembly")
        cursor += len(raw)
        instructions[pc] = (cursor, fields[2].strip())
    if cursor != end:
        raise ValueError("incomplete disassembly")

    return start, end, instructions


def check(binary):
    start, end, instructions = disassemble(binary, "confined_inference4sqrt5sqrtf")
    # All input bits may vary. Track concrete public countdowns only. Other
    # arithmetic produces unknown data. Reject any unclassified effect.
    regs = {}
    branches = Counter()
    ops = {"mov", "movd", "movzbl", "lea", "add", "and", "or", "xor", "sbb",
           "adc", "imul", "not", "neg", "shr", "shl", "cmp", "test",
           "sets", "setae", "sete", "setne", "dec"}
    saved = []
    pc = start
    previous = countdown = None
    for steps in range(2000):
        nxt, asm = instructions[pc]
        fields = asm.split(maxsplit=1)
        op = fields[0]
        args = fields[1] if len(fields) == 2 else ""
        if re.fullmatch(r"(?:data16 |cs )*nopw?\s+0x0\(%rax,%rax,1\)", asm):
            pass
        elif op in ("push", "pop"):
            if args not in ("%rbp", "%rbx", "%r12", "%r14", "%r15"):
                raise ValueError("unexpected stack register")
            if op == "push":
                saved.append(args)
            else:
                if saved.pop() != args:
                    raise ValueError("unbalanced stack")
                regs.pop(args, None)
        elif op == "jne":
            if previous != "dec" or countdown is None:
                raise ValueError("branch condition depends on unclassified data")
            branches[hex(pc)] += 1
            if countdown:
                nxt = int(args.split()[0], 16)
        elif op == "ret":
            if saved or nxt != end:
                raise ValueError("unexpected return")
            return dict(symbol_address=hex(start), symbol_bytes=end-start,
                        retired_instructions=steps+1, branch_visits=dict(branches))
        elif op in ops:
            # objdump AT&T uses destination last. Only explicit stack scratch
            # is permitted. LEA computes a register value without reading memory.
            if op != "lea":
                for operand in args.split(","):
                    if not re.fullmatch(r"%[a-z0-9]+|\$(?:0x[0-9a-f]+|[0-9]+)|-0x4\(%rsp\)", operand):
                        raise ValueError("unclassified memory operand " + operand)
            dest = args.rsplit(",", 1)[-1]
            if op == "lea" and not re.fullmatch(r"%[a-z0-9]+", dest):
                raise ValueError("unexpected LEA destination")
            if dest in ("%rsp","%esp","%sp","%spl"):
                raise ValueError("unclassified stack adjustment")
            # Countdowns are the only relevant register values. Drop them on
            # every write, including aliased writes and arithmetic with carry.
            for index in (10, 14):
                reg = f"%r{index}"
                if dest not in (reg, reg+"d", reg+"w", reg+"b"):
                    continue
                old = regs.pop(reg, None)
                if op == "mov" and dest == reg+"d" and args.startswith("$"):
                    regs[reg] = int(args.split(",")[0][1:], 16)
                if op == "dec" and dest == reg and old is not None:
                    regs[reg] = (old-1) % 2**64
            countdown = regs.get(dest) if op == "dec" else None
        else:
            raise ValueError("unclassified instruction " + asm)
        previous = op
        pc = nxt
    raise ValueError("instruction bound exceeded")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service", type=Path)
    print(json.dumps(check(cli.parse_args().service), indent=2))
