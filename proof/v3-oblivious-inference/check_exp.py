"""Check the native V3 exponential has a single x86 instruction/address trace."""
import argparse
import json
from pathlib import Path
import re
from check_sqrt import disassemble


def check(binary, suffix="confined_inference12native_float3exp", kind="T"):
    start, end, instructions = disassemble(binary, suffix, kind_expected=kind)
    # These opcodes have no implicit memory operands or control transfers.
    ops = set("add addss and cmovbe cmovp cmp cvtsi2ss cvttss2si lea mov movd movss movzbl "
              "mulss neg not or sar sbb seta setae setg setge setl shl sub ucomiss xor xorps".split())
    accesses = []
    for pc, (nxt, asm) in instructions.items():
        asm = asm.split("#", 1)[0].strip()
        if asm == "ret" and nxt == end:
            accesses.append("return address")
            continue
        op, operands = asm.split(maxsplit=1)
        if op not in ops:
            raise ValueError("unexpected opcode at " + hex(pc))
        dest = operands.rsplit(",", 1)[-1].strip()
        if dest in ("%rsp", "%esp", "%sp", "%spl"):
            raise ValueError("unclassified stack adjustment")
        if op == "lea":
            if not re.fullmatch(r"%[a-z0-9]+", dest):
                raise ValueError("unexpected LEA destination")
            continue
        for operand in operands.split(","):
            if re.fullmatch(r"%[a-z0-9]+|\$(?:0x[0-9a-f]+|[0-9]+)", operand):
                continue
            if not re.fullmatch(r"-?0x[0-9a-f]+\(%(?:rsp|rip)\)", operand):
                raise ValueError("unclassified address " + operand)
            if op.startswith("cmov"):
                raise ValueError("conditional memory operand")
            accesses.append(operand)
    if instructions[max(instructions)][1] != "ret":
        raise ValueError("no final return")
    return dict(symbol_address=hex(start), symbol_bytes=end-start,
                instructions=len(instructions), data_memory_operands_including_return=len(accesses))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service", type=Path)
    print(json.dumps(check(cli.parse_args().service), indent=2))
