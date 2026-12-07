"""Compare the bounded generator and its evaluator across the two measured services."""
import argparse
from bisect import bisect_left
import hashlib
from pathlib import Path
import re

from check_generation_value import prefix
from check_service_div import SERVICE
from check_rounds import RoundLayout, round_flow
from check_stack_wipe import SERVICE as PREVIOUS, MEMSET, memset_body
from check_wipe import block
from compare_stack_wipe import canonical, disassemble, relocations, symbols


class Build:
    def __init__(self, path, digest):
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError("different service")
        self.path = path
        self.names = symbols(path)
        self.slots = relocations(path)
        addr, = [pc for pc, name in self.names.items() if name == "memset"]
        if hashlib.sha256(memset_body(path, addr)).hexdigest() != MEMSET:
            raise ValueError("unexpected generator wipe")

    def operand(self, asm, start, end):
        op, args = canonical(asm, start, end, self.names, self.slots)
        if "data " in args:
            raise ValueError("unclassified RIP-relative data " + asm)
        # Each slot has already been resolved to the linked function symbol.
        args = re.sub(r"\*slot [0-9a-f]+ -> ", "*linked ", args)
        return op, args

    def body(self, suffix, kind):
        start, end, code = disassemble(self.path, suffix, kind_expected=kind)
        return [(pc-start, nxt-pc, self.operand(asm, start, end))
                for pc, (nxt, asm) in code.items()]

    def generator(self, revised):
        start, end, native = disassemble(self.path, "9v3_decode8generate")
        code = {pc: (nxt, " ".join(asm.split("#")[0].split(" <")[0].split()))
                for pc, (nxt, asm) in native.items()}
        # At entry RSI and RBX both carry the decoder. R12 is callee-saved
        # and the optional memset never takes R12 as an argument. Hoisting
        # this LEA across the zero-length check preserves both routes.
        if revised:
            block(code, 0x49f0e, """mov %rsi,%rbx
mov %rdi,0x40(%rsp)
lea 0x68(%rsi),%r12
mov 0x48(%rsi),%rdx
test %rdx,%rdx
je 49f33
mov 0x40(%rbx),%rdi
shl $0x2,%rdx
xor %esi,%esi
call *0x57f5b5(%rip)""")
            hoist, shift, empty = 0x49f16, 0x4a198, 0x4a259
            swap_start, swap_end = 0x49f72, 0x4a15d
            pre_wipe = 0x4a19c
        else:
            block(code, 0x4a09e, """mov %rsi,%rbx
mov %rdi,0x40(%rsp)
mov 0x48(%rsi),%rdx
test %rdx,%rdx
je 4a0bf
mov 0x40(%rbx),%rdi
shl $0x2,%rdx
xor %esi,%esi
call *0x57f411(%rip)
lea 0x68(%rbx),%r12""")
            hoist, shift, empty = 0x4a0bf, 0x4a33d, 0x4a3e9
            pre_wipe = 0x4a328
        # R15 is callee-saved. The first wipe reads neither its value nor
        # incoming flags. The second wipe receives the scaled public length.
        block(code, shift, "shl $0x2,%r15")
        end_call = block(code, pre_wipe, f"""{code[pre_wipe][1]}
mov $0x11000,%edx
mov 0x38(%rsp),%rdi
xor %esi,%esi
call *%rbx""")
        if (self.operand(native[pre_wipe][1], start, end) != ("lea", "memset,%rbx")
                or (code[shift][0] != pre_wipe if revised else end_call != shift)):
            raise ValueError("different placement of public logit scaling")
        terminal = empty - 1
        block(code, terminal, "ret")
        active = [pc for pc in code if pc <= terminal and pc not in (hoist, shift)
                  and code[pc][1] != "nop" and not code[pc][1].endswith("cs nopw 0x0(%rax,%rax,1)")]
        view = []
        for pc in active:
            op, args = self.operand(native[pc][1], start, end)
            if op.startswith("j"):
                target = int(code[pc][1].split()[1], 16)
                if target == empty:
                    if pc != (0x49f59 if revised else 0x4a0e9) or op != "je":
                        raise ValueError("unexpected zero-width route")
                    args = "zero logit width"
                else:
                    if target not in code or target > terminal:
                        raise ValueError("unexpected branch destination")
                    args = str(bisect_left(active, target))
            if revised and swap_start <= pc < swap_end:
                mapping = {"rbp":"r13","r13":"rbp","r13d":"ebp","ebp":"r13d"}
                args = re.sub(r"%(\w+)", lambda m: "%" + mapping.get(m[1], m[1]), args)
            view.append((op,args))
        return view


def check(old, new, z3):
    before, after = Build(old, PREVIOUS), Build(new, SERVICE)
    for suffix, kind in (("8evaluateNCNvCsdUTkie3h6CB_13nitro_service3runs_0EBX_", "t"),
                         ("15from_bf16_bytes", "T"), ("13nitro_service14fp_environment5valid", "t")):
        left, right = before.body(suffix, kind), after.body(suffix, kind)
        if left != right:
            raise ValueError("different instruction in " + suffix)
    left, right = before.generator(False), after.generator(True)
    if left != right:
        raise ValueError("different bounded generator operation: " +
                         str(next(((x,y) for x,y in zip(left,right) if x!=y), "different extent")))
    layout = RoundLayout(0x49fff, 0x49fa0, 0x4a15d, 0x4a071, "*0x57fa69(%rip)", "r13")
    _, _, code = disassemble(new, "9v3_decode8generate")
    if not after.names[after.slots[code[layout.step][0]+0x57fa69]].endswith("7Decoder4step"):
        raise ValueError("unexpected decoder callback")
    count = round_flow(code, layout)
    print(f"{count} integer-image round instructions checked for private control or addresses")
    prefix(z3)
    print(f"{len(left)} corresponding generator operations, constructor, evaluator and FP check matched")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("previous", type=Path)
    cli.add_argument("service", type=Path)
    cli.add_argument("z3", type=Path)
    args = cli.parse_args()
    check(args.previous, args.service, args.z3)
