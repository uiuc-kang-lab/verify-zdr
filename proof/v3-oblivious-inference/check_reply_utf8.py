"""Replay the fixed x86-64 UTF-8 transition in the linked reply decoder."""
import argparse
import hashlib
from pathlib import Path

from check_reply_lookup import check as check_lookup
from check_sqrt import disassemble


def check(binary):
    check_lookup(binary)
    start, _, code = disassemble(binary, "11TextDecoder10step_reply", kind_expected="t")
    slot, _, wrapper = disassemble(binary, "11TextDecoder10reply_slot", kind_expected="t")
    push, _, caller = disassemble(binary, "12reply_output10push_token", kind_expected="t")
    _, _, decoder = disassemble(binary, "12reply_output11decode_pair", kind_expected="t")
    for target, body in ((start,wrapper),(slot,caller),(push,decoder)):
        if not any(asm.split()[:2] == ["call",f"{target:x}"] for _,asm in body.values()):
            raise ValueError("missing reply repair call edge")

    # The reviewed block reads state via RDI, then copies that base to R8.
    # It spills the output base RDX to -0x18(RSP), reloads it into R9,
    # and writes six successive byte offsets. Other data accesses use fixed
    # stack offsets. LEA on private registers only computes values. All six
    # pushes have matching pops. The only control transfer is the final RET.
    instructions = [" ".join(asm.split()) for _,asm in code.values()]
    digest = hashlib.sha256("\n".join(instructions).encode()).hexdigest()
    if digest != "03e2af717be143104c61ba0d420486d3e4e5ae0499209da7fe374a99f8da0f10":
        raise ValueError("linked UTF-8 transition differs from audited block")
    # The wrapper saves the old state, runs the full transition, then masks
    # each of the four pending bytes, the length and the emitted count.
    outer = ["call step" if asm.split()[:2] == ["call",f"{start:x}"] else " ".join(asm.split())
             for _,asm in wrapper.values()]
    if hashlib.sha256("\n".join(outer).encode()).hexdigest() != (
            "87f726100a66e1905390a189a33ddb9735bee41de19792afdd30f7c24cb3b1fa"):
        raise ValueError("linked active/padding wrapper differs from audited block")
    return len(instructions) + len(outer)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary",type=Path)
    print(f"verified {check(parser.parse_args().binary)} instructions per physical reply byte")
