"""Replay the standalone x86 integer division candidate and exact-rational controls."""
import argparse
import ctypes
from pathlib import Path
import random
import re

from check_sqrt import disassemble
from check_wipe import block

INF = 0x7f800000
NAN = 0x7fc00000
HIDDEN = 1 << 23


def exact_div(a, b):
    """Form the exact positive rational in units of the least subnormal."""
    x, y = a & 0x7fffffff, b & 0x7fffffff
    sign = (a ^ b) & 0x80000000
    if max(x, y) > INF or x == y == 0 or x == y == INF:
        return NAN
    if x == INF or y == 0:
        return sign | INF
    if x == 0 or y == INF:
        return sign

    def units(word):
        exp, frac = divmod(word, HIDDEN)
        return ((HIDDEN + frac) << (exp - 1)) if exp else frac

    num, den = units(x) << 149, units(y)
    # Find the adjacent representable values in units of 2^-149.
    power = num.bit_length() - den.bit_length()
    power -= (num << max(-power, 0)) < (den << max(power, 0))
    spacing = max(0, power - 23)
    q, rem = divmod(num, den << spacing)
    width = den << spacing
    q += 2 * rem > width or (2 * rem == width and q % 2 == 1)
    return sign | min(INF, (spacing << 23) + q)


def schedule(path):
    start, end, native = disassemble(path, "v3_div_bits")
    code = {pc: (nxt, " ".join(asm.split(" <")[0].split()))
            for pc, (nxt, asm) in native.items()}
    ops = set("adc add and bsr cmovl cmp dec lea mov movzbl neg not or sbb seta setae "
              "setb sete setg setge setl setne shl shr sub test xor".split())
    saves = []
    returned = False
    branches = []
    for pc, (nxt, asm) in code.items():
        op, _, args = asm.partition(" ")
        if op in ("push", "pop"):
            if not re.fullmatch(r"%(rbp|rbx|r1[2-5])", args):
                raise ValueError(asm)
            if op == "push":
                saves.append(args)
            elif saves.pop() != args:
                raise ValueError("unbalanced stack")
        elif op == "ret":
            if args or saves or nxt != end:
                raise ValueError("unexpected return")
            returned = True
        elif op == "jne":
            branches.append((pc, int(args, 16)))
        elif asm == "data16 cs nopw 0x0(%rax,%rax,1)":
            continue
        elif op in ops:
            if args.split(",")[-1] in ("%rsp", "%esp", "%sp", "%spl"):
                raise ValueError("stack pointer assigned")
            if op == "lea":
                continue  # Address arithmetic has no data access.
            for operand in args.split(","):
                if not re.fullmatch(r"%\w+|\$0x[0-9a-f]+|-0x[48]\(%rsp\)", operand):
                    raise ValueError("unclassified data access " + asm)
        else:
            raise ValueError("unclassified instruction " + asm)
    if not returned or len(branches) != 1:
        raise ValueError("unexpected control flow")
    branch, head = branches[0]
    # Bind the entire loop including the last flags written before the jump.
    init, = (pc for pc, (_, asm) in code.items() if asm == "mov $0x17,%ecx")
    if block(code, init, "mov $0x17,%ecx\ndata16 cs nopw 0x0(%rax,%rax,1)") != head:
        raise ValueError("wrong loop entry")
    stop = block(code, head, """mov %ebx,%r13d
add %ebx,%r13d
xor %ebx,%ebx
cmp %r10d,%r13d
setae %bl
lea (%rbx,%r11,2),%r11d
neg %ebx
mov %ebx,-0x8(%rsp)
mov -0x8(%rsp),%eax
and %r10d,%eax
mov %r13d,%ebx
sub %eax,%ebx
dec %ecx""")
    if stop != branch:
        raise ValueError("wrong division loop exit")
    return len(code) + 22 * sum(head <= pc <= branch for pc in code)


def check(path):
    count = schedule(path)
    div = ctypes.CDLL(str(path.resolve())).v3_div_bits
    div.argtypes = (ctypes.c_uint32, ctypes.c_uint32)
    div.restype = ctypes.c_uint32
    tested = 0

    def compare(a, b):
        nonlocal tested
        got, want = div(a, b), exact_div(a, b)
        if got != want:
            raise ValueError(f"{a:08x}/{b:08x} gave {got:08x}, expected {want:08x}")
        tested += 1

    edges = [0, 1, 2, 3, 5, HIDDEN // 2, HIDDEN - 1, HIDDEN, HIDDEN + 1,
             0x3f7fffff, 0x3f800000, 0x3f800001, 0x40000000, INF - 1,
             INF, INF + 1, NAN, 0x7fffffff]
    for a in edges:
        for b in edges:
            for signs in range(4):
                compare(a | ((signs & 1) << 31), b | ((signs >> 1) << 31))
    rng = random.Random(0x332)
    for x in range(256):
        for y in range(256):
            compare((x << 23) | rng.getrandbits(23), (y << 23) | rng.getrandbits(23))
    for _ in range(200000):
        compare(rng.getrandbits(32), rng.getrandbits(32))
    print(f"{count} instructions per call, 23 quotient steps, {tested} exact-rational cases passed")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("library", type=Path)
    check(cli.parse_args().library)
