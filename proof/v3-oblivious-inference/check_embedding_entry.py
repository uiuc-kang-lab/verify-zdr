"""Connect the bounded decoder entry, embedding scan induction and return."""
import argparse
import hashlib
from pathlib import Path
import re

from check_embedding import check_loop, relocated_block
from check_sqrt import disassemble
from check_stack_wipe import SERVICE
from check_wipe import block
from compare_stack_wipe import symbols, relocations


def instructions(path, suffix):
    _, _, code = disassemble(path, suffix)
    return {
        pc: (end, " ".join(asm.split("#")[0].split(" <")[0].split()))
        for pc, (end, asm) in code.items()
    }


def check(path, z3):
    if hashlib.sha256(path.read_bytes()).hexdigest() != SERVICE:
        raise ValueError("unexpected stack-wipe service identity")
    step = instructions(path, "7decoderNtB4_7Decoder4step")
    scan = instructions(path, "9embedding4scan")
    names = symbols(path)
    slots = relocations(path)

    def callee(code, pc):
        next_pc, instruction = code[pc]
        operand = re.fullmatch(r"call \*(0x[0-9a-f]+)\(%rip\)", instruction)
        if operand is None:
            raise ValueError("expected indirect call through the relocation table")
        return names[slots[next_pc + int(operand[1], 16)]]

    # Token <= 151935, logits length = 151936, position < capacity,
    # BF16 tag = 2. RSI carries the token unchanged through this path.
    block(step, min(step), """push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x2b8,%rsp
mov $0x3,%al
cmp $0x2517f,%rsi
ja 48283
mov $0x4,%al
cmp $0x25180,%rcx
jne 48283
mov %rdi,%r14
mov 0x28(%rdi),%rcx
mov $0x2,%al
mov %rcx,0x98(%rsp)
cmp 0x60(%rdi),%rcx
jae 48283
mov (%r14),%rcx
mov 0x8(%r14),%rdi
mov 0x10(%r14),%rax
test %rcx,%rcx
je 465e5
cmp $0x1,%rcx
jne 4660a""")
    block(step, 0x4660a, """mov $0x128c0000,%r8d
cmp $0x128c0000,%rax
jb 4832b
mov %rdx,0x90(%rsp)
lea 0x28(%r14),%rax
mov %rax,0x2a8(%rsp)
lea 0x68(%r14),%rdx
mov %rdi,0xb0(%rsp)
mov %r8,0xb8(%rsp)
mov %rcx,0xa8(%rsp)
lea 0xa8(%rsp),%rdi
mov $0x400,%ecx
mov %rdx,0x2b0(%rsp)
call *0x582e81(%rip)""")
    if not callee(step, 0x46661).endswith("9embedding4scan"):
        raise ValueError("unexpected scan target")

    if callee(scan, 0x48bd1) != "memset":
        raise ValueError("unexpected output initialization target")
    check_scan(scan, z3, 0, "call *0x5808f9(%rip)")
    print("bounded step entry, BF16 descriptor, 4096-byte initialization and scan return checked")


def check_scan(scan, z3, relocation, memset_call):
    # RBX is the descriptor's byte length, R13 its element count, R12
    # the token. R14 and R15 are the output width and base respectively.
    relocated_block(scan, min(scan) - relocation, """push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x18,%rsp
mov %rcx,%r14
mov %rdx,%r15
mov %rsi,%r12
mov (%rdi),%rbp
mov 0x10(%rdi),%rbx
mov %rbx,%r13
test %rbp,%rbp
je 48bb6
mov %rbx,%r13
cmp $0x1,%ebp
jne 48ce5""", relocation)
    relocated_block(scan, 0x48ce5, """shr $1,%r13
test %r14,%r14
jne 48bbf""", relocation)
    relocated_block(scan, 0x48bbf, f"""mov %rdi,0x10(%rsp)
lea 0x0(,%r14,4),%rdx
mov %r15,%rdi
xor %esi,%esi
{memset_call}
test %r13,%r13
je 48cfa
mov 0x10(%rsp),%rax
mov 0x8(%rax),%r9
mov $0x1,%edi
xor %ecx,%ecx
xor %r11d,%r11d
xor %esi,%esi
jmp 48c5a""", relocation)
    check_loop(scan, z3, relocation=relocation)
    relocated_block(scan, 0x48cfa, """add $0x18,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""", relocation)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service", type=Path)
    parser.add_argument("z3", type=Path)
    args = parser.parse_args()
    check(args.service, args.z3)
