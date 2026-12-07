"""Bind every linked Qwen integer divide to the public BF16 embedding schedule."""
import argparse
from pathlib import Path
import re

from check_cache import instructions
from check_embedding_entry import check_scan
from check_integer_worker import Image
from check_wipe import block
from mailbox_placement import FIXED_STACK_WORKER


def check(worker, z3):
    image = Image(worker, FIXED_STACK_WORKER)
    divides = []
    for name, kind in image.functions.items():
        for pc, (_, asm) in instructions(worker, name, kind).items():
            if re.search(r"\b(?:div|idiv)[bwlq]?\b", asm):
                divides.append((pc, asm))
    if sorted(divides) != [(0xe80b, "div %r14"), (0xe854, "div %r14d")]:
        raise ValueError("different integer divide inventory")

    step = instructions(worker, "7Decoder4step", "T")
    scan = instructions(worker, "9embedding4scan", "T")
    # Enrolled BF16 object with sufficient immutable weights and valid
    # token, logits and position. Follow the taken branches to the call.
    block(step, min(step), """push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x2b8,%rsp
mov $0x3,%al
cmp $0x2517f,%rsi
ja dc43
mov $0x4,%al
cmp $0x25180,%rcx
jne dc43
mov %rdi,%r14
mov 0x28(%rdi),%rcx
mov $0x2,%al
mov %rcx,0x80(%rsp)
cmp 0x60(%rdi),%rcx
jae dc43
mov (%r14),%rcx
mov 0x8(%r14),%rdi
mov 0x10(%r14),%rax
test %rcx,%rcx
je bf65
cmp $0x1,%rcx
jne bf8a""")
    block(step, 0xbf8a, """mov $0x128c0000,%r8d
cmp $0x128c0000,%rax
jb dceb
mov %rdx,0x78(%rsp)
lea 0x28(%r14),%rax
mov %rax,0x298(%rsp)
lea 0x68(%r14),%rdx
mov %rdi,0x98(%rsp)
mov %r8,0xa0(%rsp)
mov %rcx,0x90(%rsp)
lea 0x90(%rsp),%rdi
mov $0x400,%ecx
mov %rdx,0x2a0(%rsp)
call *0x167c1c(%rip)""")
    if image.slots[step[0xbfde][0] + 0x167c1c] != min(scan):
        raise ValueError("different embedding callee")
    if image.names[image.slots[scan[0xe771][0] + 0x165569]] != "memset":
        raise ValueError("different output initialization")
    check_scan(scan, z3, 0xe7fa - 0x48c5a, "call *0x165569(%rip)")
    print(f"one reachable DIV site, {151936 * 1024 * 262:,} public operand pairs over 262 completed scans")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=Path)
    parser.add_argument("z3", type=Path)
    args = parser.parse_args()
    check(args.worker, args.z3)
