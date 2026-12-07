"""Replay the fixed reply path through the return of its typed delivery disposition."""
import argparse
import hashlib
from pathlib import Path

from check_reply_lookup import check as check_lookup
from check_reply_utf8 import check as check_repair
from check_sqrt import disassemble


def check(binary):
    repair_steps = check_repair(binary)
    functions = {"append": "10append_six", "push": "10push_token", "retain": "13retain_output",
                 "pair": "11decode_pair"}
    code = {}
    names = {}
    for name,suffix in functions.items():
        start, _, code[name] = disassemble(binary,"12reply_output"+suffix,kind_expected="t")
        names[start] = name
    slot, _, _ = disassemble(binary,"11TextDecoder10reply_slot",kind_expected="t")
    names[slot] = "slot"

    # In append, only the public capacity controls the initial JE and the
    # loop's JNE. R11 visits [0,capacity); it addresses the sole output load
    # and store. The six source bytes have fixed displacements. Private
    # offsets select register values. R10's final value updates the count
    # through its original pointer. Retain uses the same ascending sweep.
    # Push takes its trip count from the descriptor's physical extent.
    # The lookup replay independently establishes 128 for both extents.
    expected = {"append":"6d1bc92614ff4af8955c4e4ac6d6bb97474ccc5cbd7b9d81c9a7cec3e43349be", "push":"6e2364f8b429fdba380d4f607c4a0fc32b9b0bad4b05be8b7b2d3641f3e08769", "retain":"012f35caa5b8ca88a497328a4a379e07e054caf7dc530439c120197e2222d0ed", "pair":"0f018b8de61090c47a079b256d05f908445227219f21ead85c40fa0f34b73e52"}
    costs = {"slot":repair_steps}
    for name in ("append","retain","push","pair"):
        body = code[name]
        start = min(body)
        normalized = []
        for pc,(end,asm) in body.items():
            op = " ".join(asm.split(" <")[0].split())
            if op.startswith("call "):
                op = "call "+names[int(op.split()[1],16)]
            elif op.startswith("j"):
                if name == "pair":
                    raise ValueError("private result affects control in decode_pair")
                branch,address = op.split()
                op = f"{branch} +{int(address,16)-start:x}"
            normalized.append(op)
        digest = hashlib.sha256("\n".join(normalized).encode()).hexdigest()
        if digest != expected[name]:
            raise ValueError(f"unreviewed {name} block {digest}")

        # Count instructions along the audited public branches for capacity
        # 256. Child costs include their return, including the masked result.
        iterations = 128 if name == "push" else 256
        visits = 0
        steps = 0
        pc = start
        while True:
            end,asm = body[pc]
            fields = asm.split()
            op = fields[0]
            steps += 1
            if op == "ret":
                break
            if op == "call":
                steps += costs[names[int(fields[1],16)]]
            elif op == "jne":
                visits += 1
                if visits < iterations:
                    end = int(fields[1],16)
            elif op == "jmp":
                end = int(fields[1],16)
            elif op.startswith("j") and op != "je":
                raise ValueError(f"unclassified branch {asm}")
            pc = end
        if name != "pair" and visits != iterations:
            raise ValueError(f"unexpected {name} trip count")
        costs[name] = steps
    return costs["pair"] + check_lookup(binary)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary",type=Path)
    print(f"{check(parser.parse_args().binary):,} instructions from fixed reply record to returned length and status")
