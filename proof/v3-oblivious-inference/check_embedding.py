"""Validate the live BF16 x86 scan loop and its single-iteration induction rule."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
from check_sqrt import disassemble

SERVICE = "4cd79565bc4e86f762e546ff58a3d85b7c6d0e6e5e1d286637543cabc6033e3a"

# Basic blocks in execution order. AT&T destinations are last. Branch targets
# identify all alternatives, including error exits eliminated by the SMT check.
BLOCKS = (
    (0x48c5a, """mov %rsi,%rax
or %r14,%rax
shr $0x20,%rax
je 48cb0"""),
    (0x48cb0, """mov %esi,%eax
xor %edx,%edx
div %r14d
cmp $0x2,%ebp
jne 48c76
lea -0x1(%rdi),%r8
cmp %rbx,%r8
jae 48d09
cmp %rbx,%rdi
jae 48d2f
movzbl -0x1(%r9,%rdi,1),%r10d
shl $0x10,%r10d
movzbl (%r9,%rdi,1),%r8d
shl $0x18,%r8d
or %r10d,%r8d
jmp 48c0d"""),
    (0x48c0d, """xor %r10d,%r10d
cmp %r12,%rax
sete %r10b
mov (%r15,%rdx,4),%eax
neg %r10d
mov %r10d,0xc(%rsp)
lea 0xc(%rsp),%r10
xor %eax,%r8d
and 0xc(%rsp),%r8d
xor %eax,%r8d
mov %r8d,(%r15,%rdx,4)
inc %r11
cmp %r14,%r11
mov $0x0,%eax
cmove %rax,%r11
inc %rsi
add $0x2,%rdi
add $0x4,%rcx
cmp %rsi,%r13
je 48cfa"""),
)


def check(binary, z3):
    if hashlib.sha256(binary.read_bytes()).hexdigest() != SERVICE:
        raise ValueError("unexpected service identity")
    _, _, code = disassemble(binary, "confined_inference9embedding4scan")
    check_loop(code, z3)


def relocated_block(code, start, lines, relocation=0):
    pc = start + relocation
    for expected in lines.splitlines():
        if relocation and expected.startswith("j"):
            jump, target = expected.split()
            expected = f"{jump} {int(target, 16) + relocation:x}"
        pc, asm = code[pc]
        actual = " ".join(asm.split(" <", 1)[0].split())
        if actual != expected:
            raise ValueError(f"expected {expected}, found {actual}")
    return pc


def check_loop(code, z3, *, relocation=0):
    count = 0
    for start, lines in BLOCKS:
        pc = relocated_block(code, start, lines, relocation)
        count += len(lines.splitlines())
    if pc != BLOCKS[0][0] + relocation:
        raise ValueError("unexpected loop fallthrough")
    smt = Path(__file__).with_name("embedding_iteration.smt2")
    result = subprocess.run([z3, smt], capture_output=True, text=True, check=True)
    if result.stdout.splitlines() != ["sat", "unsat", "sat", "unsat"]:
        raise ValueError("scan induction failed: " + result.stdout)
    print(f"{count} instructions per BF16 element, 155582464 iterations; induction checked")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service", type=Path)
    parser.add_argument("z3", type=Path)
    args = parser.parse_args()
    check(args.service, args.z3)
