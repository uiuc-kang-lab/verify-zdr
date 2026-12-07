"""Check the record predicate and the checkpoint instructions in the measured client."""
import argparse
import hashlib
from pathlib import Path

from check_cache import instructions
from check_client_reply import parser
from check_wipe import block
from compare_stack_wipe import relocations, symbols
from development_profiles import CHECKPOINT_CLIENT


def qualification(code):
    block(code, 0x5bb1cc, """cmpb $0x0,0x18(%rsp)
jne 5bb505
mov %rsp,%rdi
call *0x427700(%rip)
cmp $0x10,%rdx
jne 5bb505
cmpl $0x31413356,(%rax)
jne 5bb23a""")
    pc = 0x5bb1f2
    for offset in range(4, 16):
        branch = "je 5bb253" if offset == 15 else "jne 5bb23a"
        pc = block(code, pc, f"cmpb $0x0,{offset:#x}(%rax)\n{branch}")
    if pc != 0x5bb23a:
        raise ValueError("different padded-record fallback")
    block(code, pc, """lea 0x40(%rsp),%rdi
mov %rax,%rsi
call *0x4276a0(%rip)
cmpl $0x1,0x40(%rsp)
jne 5bb505
mov 0x8(%r14),%rbx
mov $0x1,%ecx
xor %eax,%eax
lock cmpxchg %ecx,(%rbx)""")


def check(binary, z3):
    if hashlib.sha256(binary.read_bytes()).hexdigest() != CHECKPOINT_CLIENT:
        raise ValueError("different readiness client")
    names, slots = symbols(binary), relocations(binary)
    for slot, suffix in ((0x9e28e0, "8Response4body"), (0x9e28e8, "7v3_wire12decode_reply"),
                         (0x9e2a30, "clock_gettime"), (0x9e2818, "clock_nanosleep"),
                         (0x9e2848, "12UnixDatagram4send")):
        if not names[slots[slot]].endswith(suffix):
            raise ValueError(f"different checkpoint helper at {slot:#x}: {names[slots[slot]]}")
    worker = instructions(binary, names[0x5bb150], "t")
    timer = instructions(binary, names[0x5b6480], "t")
    qualification(worker)
    parser(instructions(binary, "7v3_wire12decode_reply", "T"), z3)
    block(worker, 0x5bb2d6, """lea 0x40(%rsp),%rsi
mov $0x1,%edi
call *0x42774a(%rip)
test %eax,%eax
je 5bb454""")
    block(worker, 0x5bb454, """imul $0x3b9aca00,0x40(%rsp),%rax
add 0x48(%rsp),%rax
cmp %rax,(%r14)
jbe 5bb4e6""")
    block(timer, 0x5b65af, """mov 0x42c262(%rip),%r14
cs nopw 0x0(%rax,%rax,1)
mov $0x1,%edi
mov $0x1,%esi
mov %r13,%rdx
xor %ecx,%ecx
call *%r14
cmp $0x4,%eax
je 5b65c0
test %eax,%eax
jne 5b666e
mov $0x1,%ecx
xor %eax,%eax
lock cmpxchg %ecx,0x0(%rbp)""")
    block(timer, 0x5b6721, """mov 0x70(%rsp),%r13
cmp $0xffffffffffffffff,%r13
setne 0x30(%rsp)
lea 0x30(%rsp),%rsi
mov $0x1,%edx
mov %r12,%rdi
call *0x42c106(%rip)""")
    # This change would make the genuine zero-token status skip the commit.
    bad = dict(worker)
    bad[0x5bb238] = (bad[0x5bb238][0], "je 5bb505")
    try:
        qualification(bad)
    except ValueError:
        return
    raise ValueError("status-dependent readiness control passed")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client", type=Path)
    cli.add_argument("z3", type=Path)
    args = cli.parse_args()
    check(args.client, args.z3)
    print("verified checkpoint instruction blocks, reply parser and status control")
