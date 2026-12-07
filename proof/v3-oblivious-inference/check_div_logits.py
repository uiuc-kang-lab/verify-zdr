"""Compose the integer-image final hidden vector through the returned canonical logits."""
import argparse
from pathlib import Path

from check_activation import residual
from check_cache import instructions
from check_client_reply import solve
from check_div_norm import check as normalization
from check_token import Lift
from check_wipe import block
from compare_stack_wipe import symbols


def projection(code, names):
    # R14 points to the live decoder, R15 to its normalization output,
    # and frame slot 0x78 to the caller's full vocabulary logits buffer.
    # Establish R15 on the BF16 down-projection route. Both kernels follow
    # the callee-saved ABI; the residual loop does not assign R15.
    block(code, 0x487d4, """mov $0x3002400,%eax
mov 0x50(%rsp),%rdx
test %rdx,%rdx
lea 0xb8(%rsp),%rbx
je 48809
cmp $0x1,%rdx
lea 0x1068(%r14),%r15
jne 48817""")
    block(code, 0x48817, """cmpb $0x0,0x14(%rsp)
jne 48c07
mov $0x600000,%ecx
mov $0x1801200,%eax
mov 0x30(%rsp),%rsi
add %rax,%rsi
mov %rsi,0xc0(%rsp)
mov %rcx,0xc8(%rsp)
mov %rdx,0xb8(%rsp)
mov $0xc00,%edx
mov $0x400,%r8d
mov %rbx,%rdi
lea 0x9068(%r14),%rsi
lea 0x8068(%r14),%rcx
call 49a80
xor %eax,%eax
nop""")
    if residual(code, 0x48870) != 0x488e8:
        raise ValueError("residual does not reach layer test")
    block(code, 0x488e8, """mov 0x90(%rsp),%rax
inc %rax
cmp $0x1c,%rax
jne 47210
mov (%r14),%rax
mov 0x8(%r14),%rcx
mov 0x10(%r14),%rdx
test %rax,%rax
je 489d5
cmp $0x1,%rax
jne 489f0""")
    block(code, 0x489f0, """mov %rdx,%rsi
and $0xfffffffffffffffe,%rsi
cmp $0x470df800,%rdx
jb 48c6c
add $0xffffffffb8f20800,%rsi
mov $0x470df800,%edi
mov %rsi,%rdx
add %rdi,%rcx
mov %rcx,0xc0(%rsp)
mov %rdx,0xc8(%rsp)
mov %rax,0xb8(%rsp)
lea 0xb8(%rsp),%rdx
mov $0x400,%esi
mov $0x400,%r8d
lea 0x68(%r14),%rdi
mov %r15,%rcx
call 48ce0
mov (%r14),%rax
mov 0x8(%r14),%rcx
mov 0x10(%r14),%rdx
test %rax,%rax
je 48a80
cmp $0x1,%rax
jne 48a9d""")
    block(code, 0x48a9d, """mov $0x128c0000,%esi
cmp $0x128c0000,%rdx
jb 48c7e
mov %rcx,0xc0(%rsp)
mov %rsi,0xc8(%rsp)
mov %rax,0xb8(%rsp)
lea 0xb8(%rsp),%rbx
mov $0x400,%edx
mov $0x25180,%r8d
mov %rbx,%rdi
mov %r15,%rsi
mov 0x78(%rsp),%r14
mov %r14,%rcx
call 49a80
xor %ecx,%ecx
nop""")
    if not names[0x48ce0].endswith("11transformer4norm") or not names[0x49a80].endswith("7decoder6matvec"):
        raise ValueError("different final projection helpers")
    embedding = 151936 * 1024
    per_layer = 2*1024 + 2*128 + 2*2048*1024 + 2*1024*1024 + 3*3072*1024
    last = 2*(embedding + 28*per_layer)
    if (2*embedding != 0x128c0000 or last != 0x470df800 or
            (last+0xffffffffb8f20800) % (1 << 64) != 0 or last+2048 != 1192099840):
        raise ValueError("different source weight layout")


def canonicalize(code,z3):
    # Track the actual emitted mask, including the carry from CMP, on an
    # arbitrary 32-bit output of the final matrix. Check the loop bounds
    # separately so no distribution of genuine logits is assumed.
    lift = Lift()
    loc = "(%r14,%rcx,4)"
    raw = lift.read(loc,32)
    lift.block(code,0x48af0,0x48b26)
    result = lift.read(loc,32)
    expected = f"(ite (bvugt (bvand {raw} #x7fffffff) #x7f800000) #x7fc00000 {raw})"
    solve(z3,"\n".join(lift.lines+[f"(assert (distinct {result} {expected}))","(check-sat)"]),["unsat"])
    block(code,0x48b26,"""inc %rcx
mov $0xff,%al
cmp $0x25180,%rcx
jne 48af0
jmp 489c3""")
    block(code,0x489c3,"""add $0x20b8,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")


def check(old, service, z3):
    normalization(old, service, z3)
    code = instructions(service,"7decoderNtB4_7Decoder4step","T")
    projection(code,symbols(service))
    canonicalize(code,z3)
    print("final BF16 scale slice, tied vocabulary matrix and 151936 canonical output words checked")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("previous",type=Path)
    cli.add_argument("service",type=Path)
    cli.add_argument("z3",type=Path)
    args=cli.parse_args()
    check(args.previous,args.service,args.z3)
