"""Check the pinned cover prompt and the external-byte-to-datagram native path."""
import argparse
import hashlib
from pathlib import Path

from check_cache import instructions
from check_wipe import block
from compare_stack_wipe import relocations, rodata, symbols
from development_profiles import COVER_CLIENT, LOCAL_RECEIPT_CLIENT, CUT_QUERY_CLIENT, CUT_QUERY_REAL


def check(binary):
    digest = hashlib.sha256(binary.read_bytes()).hexdigest()
    if digest == CUT_QUERY_REAL:
        return check_cut_real(binary)
    if digest == CUT_QUERY_CLIENT:
        return check_cut_query(binary)
    if digest == LOCAL_RECEIPT_CLIENT:
        return check_local(binary)
    if digest != COVER_CLIENT:
        raise ValueError("different cover transport executable")
    names, got = symbols(binary), relocations(binary)
    base, data = rodata(binary)
    if data[0xae431-base:0xae431-base+5] != b"hello":
        raise ValueError("unexpected cover bytes")
    prepare = instructions(binary,names[0x5bc870],"t")
    block(prepare,0x5bc8a8,"""mov $0x5,%r14d
lea -0x50e484(%rip),%r13
xor %r12d,%r12d
jmp 5bc8d7""")
    if ("18default_read_exact" not in names[0x5b3d80]
            or "try_clone_to_owned" not in names[got[0x9e0fc8]]
            or "12UnixDatagram4send" not in names[got[0x9e0fd8]]):
        raise ValueError("different disclosure channel")
    run = instructions(binary,names[0x5b3eb0],"t")
    block(run,0x5b410b,"""movl $0x0,0x58(%rsp)
lea 0x70(%rsp),%rdi
lea 0x58(%rsp),%rsi
call *0x42cea5(%rip)
cmpl $0x1,0x70(%rsp)
jne 5b4134""")
    block(run,0x5b4134,"""mov 0x74(%rsp),%eax
mov %eax,0xc(%rsp)
lea 0xc(%rsp),%rdi
lea 0xa(%rsp),%rsi
mov $0x1,%edx
call 5b3d80
mov %rax,%r14
mov 0xc(%rsp),%edi
call *0x42ce73(%rip)
test %r14,%r14
jne 5b41b5
cmpb $0x1,0xa(%rsp)
jbe 5b4177""")
    block(run,0x5b4177,"""lea 0xa(%rsp),%rsi
mov $0x1,%edx
mov %r12,%rdi
call *0x42ce4e(%rip)
mov %rdx,%r14
test $0x1,%al
jne 5b41b5
cmp $0x1,%r14
je 5b42bc""")


def check_local(binary):
    names, got = symbols(binary), relocations(binary)
    if ("write_all" not in names[0x5c07f0] or "default_read_exact" not in names[0x5b8660]
            or "12UnixDatagram4send" not in names[got[0x9e23b0]]):
        raise ValueError("different local ticket transport")
    worker = instructions(binary,names[0x5b5eb0],"t")
    block(worker,0x5b6102,"""imul $0x3b9aca00,0x40(%rsp),%rax
add 0x48(%rsp),%rax
cmp %rax,(%r12)
movaps 0x10(%rsp),%xmm0
jbe 5b6368""")
    run = instructions(binary,names[0x5b7bf0],"t")
    block(run,0x5b7ff0,"""mov 0x60(%rsp),%r15
cmp $0xffffffffffffffff,%r15
setne %bpl
setne 0xa0(%rsp)
lea 0x18(%rsp),%rdi
lea 0xa0(%rsp),%rsi
mov $0x1,%edx
call 5c07f0
test %rax,%rax
jne 5b808a
lea 0x18(%rsp),%rdi
lea 0x17(%rsp),%rsi
mov $0x1,%edx
call 5b8660
test %rax,%rax
jne 5b808a
cmp %bpl,0x17(%rsp)
jbe 5b804f""")
    block(run,0x5b804f,"""lea 0x17(%rsp),%rsi
mov $0x1,%edx
mov %r12,%rdi
call *0x42a34e(%rip)""")


def check_cut_query(binary):
    names, got = symbols(binary), relocations(binary)
    if ("write_all" not in names[0x5c1950] or "default_read_exact" not in names[0x5b7a40]
            or "5Armed4wait" not in names[0x5c15b0] or "12UnixDatagram4send" not in names[got[0x9e3478]]):
        raise ValueError("different checkpoint I/O")
    worker = instructions(binary,names[0x5ba070],"t")
    block(worker,0x5ba302,"""imul $0x3b9aca00,0x40(%rsp),%rax
add 0x48(%rsp),%rax
cmp %rax,(%r12)
jbe 5ba3bf""")
    coordinator = instructions(binary,names[0x5b7b70],"t")
    block(coordinator,0x5b7c75,"""call 5c15b0
mov %rax,%r14
test %rax,%rax
jne 5b7d00""")
    from check_timed_poll import dominates
    # Under ordinary returns from callees, each success edge must precede
    # the public send, including the local upper-bound check for the bit.
    for success in ((0x5b7c80,0x5b7c82),(0x5b7e51,0x5b7e53),(0x5b7e6a,0x5b7e6c),
                    (0x5b7e70,0x5b7e8b),(0x5b7e96,0x5b7faf)):
        dominates(coordinator,0x5b7fbc,success)
    block(coordinator,0x5b7e23,"""mov 0x30(%rsp),%r15
cmp $0xffffffffffffffff,%r15
setne %bl
setne 0x80(%rsp)
lea 0x4(%rsp),%rdi
lea 0x80(%rsp),%rsi
mov $0x1,%edx
call 5c1950
test %rax,%rax
jne 5b7e9c
lea 0x4(%rsp),%rdi
lea 0x2(%rsp),%rsi
mov $0x1,%edx
call 5b7a40
test %rax,%rax
jne 5b7e9c
cmp %bl,0x2(%rsp)
jbe 5b7e8b""")
    block(coordinator,0x5b7e8b,"""mov %r13,%rdi
call 5c15b0
test %rax,%rax
je 5b7faf""")
    block(coordinator,0x5b7faf,"""lea 0x2(%rsp),%rsi
mov $0x1,%edx
mov %r12,%rdi
call *0x42b4b6(%rip)
mov %rdx,%r14
test $0x1,%al
jne 5b7e9f
cmp $0x1,%r14
je 5b800b""")


def check_cut_real(binary):
    from check_timed_poll import dominates
    names, got = symbols(binary), relocations(binary)
    if ("5Armed4wait" not in names[0x5ba9d0] or "12UnixDatagram4send" not in names[got[0x9e2f30]]
            or "qualifies" not in names[0x5bab30]):
        raise ValueError("different genuine checkpoint path")
    worker = instructions(binary,names[0x5bf610],"t")
    block(worker,0x5bfd57,"call 5bab30")
    block(worker,0x5c0240,"""imul $0x3b9aca00,0x340(%rsp),%rax
add 0x348(%rsp),%rax
mov 0x28(%rsp),%rcx
cmp %rax,(%rcx)
jbe 5c0624""")
    coordinator = instructions(binary,names[0x5b2730],"t")
    block(coordinator,0x5b284a,"""call 5ba9d0
test %rax,%rax
jne 5b2a8d""")
    block(coordinator,0x5b292a,"""call 5ba9d0
mov 0x80(%rsp),%r12
test %rax,%rax
jne 5b2986
cmp $0xffffffffffffffff,%r12
setne 0x40(%rsp)
lea 0x40(%rsp),%rsi
mov $0x1,%edx
mov 0x68(%rsp),%rdi
call *0x4305d6(%rip)""")
    for success in ((0x5b2852,0x5b2858),(0x5b293a,0x5b293c)):
        dominates(coordinator,0x5b2954,success)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary",type=Path)
    check(cli.parse_args().binary)
    print("verified pinned checkpoint client notification path")
