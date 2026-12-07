"""Check decoded stdout ranges in the two enrolled V3 reader executables."""
import argparse
from pathlib import Path

from addressed_reference import REFERENCE, digest
from check_cache import instructions
from check_timed_poll import dominates
from check_wipe import block
from compare_stack_wipe import symbols, relocations
from development_profiles import DISPATCH_REAL


def genuine(binary):
    if digest(binary)!=DISPATCH_REAL:
        raise ValueError("different genuine dispatcher")
    names,slots=symbols(binary),relocations(binary)
    main=instructions(binary,"12nitro_client4main","t")
    if not (names[slots[0x9e3ea0]].endswith("7v3_wire12decode_reply")
            and names[slots[0x9e3ea8]].endswith("15verified_decode6decode")
            and "16release_response" in names[0x5b19b0]
            and names[slots[0x9e3d20]].endswith("5Write5write")):
        raise ValueError("different genuine output helper")
    block(main,0x5b5233,"""call *0x42ec67(%rip)
cmpb $0x0,0x758(%rsp)
je 5b52d4""")
    block(main,0x5b5285,"""lea 0x758(%rsp),%rcx
mov $0x400,%r8d
mov %r12,%rdx
mov $0x1,%r9d
call *0x42ec06(%rip)
cmpb $0x1,0x70(%rsp)
jne 5b52e5""")
    block(main,0x5b52e5,"""mov 0x78(%rsp),%rax
cmp $0x401,%rax
jae 5b548f
lea 0x758(%rsp),%rsi
xor %edi,%edi
mov %rax,%rdx
call 5b19b0""")
    for edge in ((0x5b5241,0x5b5247),(0x5b52a7,0x5b52e5),(0x5b52f0,0x5b52f6)):
        dominates(main,0x5b5303,edge)

    writer=instructions(binary,names[0x5b19b0],"t")
    block(writer,0x5b19da,"mov %rdx,%rbx\nmov %rsi,%r12")
    block(writer,0x5b1a25,"mov 0x4322f4(%rip),%r14\nxor %ebp,%ebp\nmov %r12,0x20(%rsp)\njmp 5b1a4e")
    block(writer,0x5b1a4e,"""mov %rbx,%r13
sub %rbp,%r13
lea (%r12,%rbp,1),%rsi
mov %r15,%rdi
mov %r13,%rdx
call *%r14
cmp $0x1,%rax
jne 5b1a90""")
    block(writer,0x5b1a90,"""cmp %rdx,%r13
jb 5b1b32
test %rdx,%rdx
je 5b1b4e
add %rdx,%rbp
cmp %rbx,%rbp
jb 5b1a4e
jmp 5b1b11""")


def reference(binary):
    if digest(binary)!=REFERENCE:
        raise ValueError("different private reader")
    names,slots=symbols(binary),relocations(binary)
    for slot,suffix in ((0x6100c0,"5stdin"),(0x6100d0,"4Read10read_exact"),
                        (0x6100e0,"7v3_wire12decode_reply"),(0x6100e8,"15verified_decode6decode"),
                        (0x6100b8,"6stdout"),(0x6100f8,"5Write9write_all")):
        if not names[slots[slot]].endswith(suffix):
            raise ValueError("different private open helper")
    main=instructions(binary,"17v3_private_record4main","t")
    # Check the success path of the open command. The separate prepare
    # command also writes to stdout, carrying a fixed-width private record.
    block(main,0x52d55d,"""call *0xe2b5d(%rip)
mov %rax,0x50(%rsp)
lea 0x50(%rsp),%rdi
lea 0x70(%rsp),%rsi
mov $0x10,%edx
call *0xe2b53(%rip)
test %rax,%rax
je 52dac6""")
    block(main,0x52dac6,"""lea 0x530(%rsp),%rdi
lea 0x70(%rsp),%rsi
call *0xe2607(%rip)
cmpl $0x1,0x530(%rsp)
jne 52dbb2""")
    block(main,0x52db25,"""lea 0x530(%rsp),%rcx
mov $0x400,%r8d
mov %r12,%rdx
mov $0x1,%r9d
call *0xe25a6(%rip)
cmpb $0x1,0x30(%rsp)
jne 52dbfb""")
    block(main,0x52dbfb,"""mov 0x38(%rsp),%r15
call *0xe24b2(%rip)
mov %rax,0x110(%rsp)
cmp $0x401,%r15
jae 52e577
lea 0x110(%rsp),%rdi
lea 0x530(%rsp),%rsi
mov %r15,%rdx
call *0xe24c4(%rip)""")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("reader",type=Path)
    args=cli.parse_args()
    genuine(args.client)
    reference(args.reader)
    print("verified decoded buffer handoffs and genuine positive short-write cursor")
