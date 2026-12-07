"""Check the reachable combining-class traversal in the two pinned images."""
import argparse
import hashlib
import struct
import subprocess
from pathlib import Path

from check_cache import instructions
from check_decomposition_native import TABLE, compare_encoder
from check_fixed_suffix import check as check_formatter, check_validation
from check_wipe import block

CLIENT = "849368611219a5de7201f88e6eb45810786eba5bb49c29017f0a6dc69a802249"
HELPER = "4c049d9cdc5779cb4f9dfa03f624022cdb524e6a0d9b33ce26d9f2bce7134d8b"


def check_decomposition_capacity():
    table = (Path(__file__).resolve().parents[2] / "models/tokenizer/decompositions.bin").read_bytes()
    if hashlib.sha256(table).hexdigest() != TABLE:
        raise ValueError("different enrolled decomposition table")
    lengths = {cp: length for cp, length, *_ in struct.iter_unpack("<6I", table)}
    # Missing scalars produce one part. The algorithm overrides table rows
    # for Hangul with at most three parts per three-byte syllable.
    for cp, count in lengths.items():
        width = len(chr(cp).encode("utf-8"))
        if not 1 <= count <= 4 or 2*count > 3*width or (width == 1 and count != 1):
            raise ValueError("decomposition exceeds the scalar expansion bound")
    if lengths.get(0x0390) != 3 or len(chr(0x0390).encode("utf-8")) != 2:
        raise ValueError("missing tight 64-byte expansion witness")


def check(path, checksum, validation=check_validation):
    check_formatter(path, checksum, fixed_utf8=True, validation=validation)
    code = instructions(path, "14combining_scan6lookup", "t")
    start = min(code)
    # rdx/rcx hold the public interval. rsi holds the private scalar.
    # The out-of-bounds edge is unreachable for mid < 810.
    block(code, start, f"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x18,%rsp
xor %eax,%eax
mov %rcx,%rbx
sub %rdx,%rbx
je {start+0xa2:x}
mov %rcx,0x10(%rsp)
shr $1,%rbx
add %rdx,%rbx
lea 0x0(,%rbx,8),%rax
cmp $0x1950,%rax
jae {start+0xb1:x}
xor %r14d,%r14d
xor %r13d,%r13d
cmp (%rdi,%rbx,8),%esi
mov 0x4(%rdi,%rbx,8),%eax
mov %eax,0xc(%rsp)
sete %r13b
sbb %r14d,%r14d
mov %rdi,%r15
mov %esi,%r12d
mov %rbx,%rcx
call {start:x}
mov %eax,%ebp
inc %rbx
mov %r15,%rdi
mov %r12d,%esi
mov %rbx,%rdx
mov 0x10(%rsp),%rcx
call {start:x}
mov %eax,%ecx
mov 0xc(%rsp),%eax
mov %r14d,0x4(%rsp)
lea 0x4(%rsp),%rdx
xor %ecx,%ebp
and 0x4(%rsp),%ebp
xor %ecx,%ebp
neg %r13d
mov %r13d,0x8(%rsp)
lea 0x8(%rsp),%rcx
xor %ebp,%eax
and 0x8(%rsp),%eax
xor %ebp,%eax
add $0x18,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("client", "helper", "previous_helper"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    check_decomposition_capacity()
    check(args.client, CLIENT)
    check(args.helper, HELPER)
    compare_encoder(args.helper, args.previous_helper, padded=True, formatted=True)
    # Descending classes force reordering. Equal classes must stay stable.
    for prompt in ("a\u0315\u0300", "a\u0301\u0300", "a" + "\u0315\u0300"*15):
        previous, current = (subprocess.check_output([exe], input=prompt.encode())
                             for exe in (args.previous_helper, args.helper))
        if not any(previous) or previous != current:
            raise ValueError("changed encoder output on combining-mark input")
    print("both combining-class traversals and bounded encoder controls matched")
