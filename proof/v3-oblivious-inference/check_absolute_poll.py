"""Check the absolute guest wait, cancellation poll and response-write guards."""
import argparse
from pathlib import Path

from check_cache import instructions
from check_generation_value import forwarded
from check_response_release import writer_paths
from check_timed_poll import SERVICE as PREVIOUS, dominates
from check_wipe import block
from compare_response_decoder import Image, compare_inference

SERVICE = "df4ed033d533039ab9b318c994366f2167f5bc75b6124f35775aa91ff76445c4"


def check(prior, binary):
    image = Image(binary, SERVICE)
    sites = compare_inference(Image(prior, PREVIOUS), image)

    def code(address, kind="t"):
        return instructions(binary, image.names[address], kind)

    for slot, entry in ((0x5ca610, 0x21eb0), (0x5ca478, 0x21f00),
                        (0x5cadb0, 0x213c0), (0x5ca6c0, 0x21320)):
        if image.slots[slot] != entry:
            raise ValueError("different deadline helper")
    for slot, symbol in ((0x5ca5e0, "clock_gettime"), (0x5cabc0, "clock_nanosleep"),
                         (0x5ca818, "poll")):
        if not image.names[image.slots[slot]].endswith(symbol):
            raise ValueError(f"different binding for {symbol}")

    # The same session-local cell is carried in the producer closure and
    # the request stream. Resolve both pointers across their native calls.
    session = code(0x14d80)
    block(session, 0x15705, "lea 0x88(%rsp),%r15")
    block(session, 0x15884, "call *0x5b4cfe(%rip)")
    if not image.names[image.slots[0x5ca588]].endswith("16slice_index_fail"):
        raise ValueError("different panic edge")
    dominates(session, 0x15993, (0x15705, 0x1570d), (0x15884,))
    forwarded({k:v for k,v in session.items() if 0x1570d<=k<=0x15993},
              0x15993, "r15", "r15", 0)
    block(session, 0x15900, "movq $0x0,0x88(%rsp)")
    block(session, 0x15993, "mov %r15,0x11348(%rsp)")
    block(session, 0x159e1, "lea 0x2d0(%rsp),%rcx\nlea 0x88(%rsp),%r8\ncall 14120")
    protocol = code(0x14120)
    forwarded(protocol, 0x14747, "r8", "rax", 0x50-0x9b8-48, 0x142a1)
    forwarded(protocol, 0x147e8, "rcx", "rdx", 0x68-0x9b8-48, 0x142a1)
    block(protocol, 0x14747, "mov %rax,0x4f0(%rsp)")
    block(protocol, 0x147e8, "call 1b990")
    block(protocol, 0x14809, "lea 0x4d8(%rsp),%rdi\ncall 1a6f0")
    arm = code(0x21320, "T")
    block(arm, 0x21325, """mov %rdi,%rbx
lea 0x8(%rsp),%rdi
mov $0x1,%esi
call *0x5a92d8(%rip)
cmpl $0x1,0x8(%rsp)
jne 2134e""")
    block(arm, 0x2134e, """mov $0xb4,%eax
add 0x10(%rsp),%rax
jo 21397
cmpb $0x0,(%rbx)
je 2137b""")
    block(arm, 0x2137b, """mov 0x18(%rsp),%rcx
movq $0x1,(%rbx)
mov %rax,0x8(%rbx)
mov %rcx,0x10(%rbx)""")
    wait = code(0x213c0, "T")
    block(wait, 0x213c9, """cmpl $0x1,(%rdi)
jne 2142f
mov %rdi,%rbx
add $0x8,%rbx
lea 0x8(%rsp),%rdi
mov $0x1,%esi
mov $0x1,%edx
mov %rbx,%rcx
call *0x5a908b(%rip)
cmpl $0x1,0x8(%rsp)
jne 21423
lea 0x8(%rsp),%r14
lea 0xb00(%rip),%r15
mov 0xc(%rsp),%edi
cmp $0x4,%edi
jne 2144f
mov %r14,%rdi
mov $0x1,%esi
mov $0x1,%edx
mov %rbx,%rcx
call *%r15
cmpb $0x0,0x8(%rsp)
jne 21400
xor %eax,%eax""")
    block(code(0x21f00, "T"), 0x21f0f, """mov %rsp,%rax
mov %esi,%edi
mov %edx,%esi
mov %rcx,%rdx
mov %rax,%rcx
call *0x5a8c9e(%rip)""")
    # CLOCK_MONOTONIC = 1 and TIMER_ABSTIME = 1 take the x86-64
    # clock_nanosleep syscall (230). The third argument is the stored target.
    block(code(0xa59fd, "T"), 0xa59fd, """cmp $0x3,%edi
je a5a5e
mov %edi,%eax
sub $0x8,%rsp
mov %rdx,%r10
mov %rcx,%r11
or %esi,%eax
je a5a3a
sub $0x8,%rsp
movslq %esi,%rdx
mov %rcx,%r8
movslq %edi,%rsi
push $0x0
mov %r10,%rcx
xor %r9d,%r9d
mov $0xe6,%edi
call a5126""")
    block(code(0xa5126), 0xa5126, "jmp a510c")
    block(code(0xa510c), 0xa510c, """mov %rdi,%rax
mov %r8,%r10
mov %rsi,%rdi
mov %r9,%r8
mov %rdx,%rsi
mov 0x8(%rsp),%r9
mov %rcx,%rdx
syscall
ret""")
    # Reaching the cancellation poll requires a successful wait.
    handler = code(0x1b990)
    forwarded(handler, 0x1c30e, "rdx", "rbx", 0x58-0x808-48)
    block(handler, 0x1c321, "mov 0x11078(%rbx),%rax\nmov %rax,0x40(%rsp)")
    if 0x11348-0x2d0 != 0x11078 or 0x4f0-0x4d8 != 24:
        raise ValueError("different deadline field layout")
    block(handler, 0x1c393, """mov 0x40(%rsp),%rdi
call *0x5aea12(%rip)
test %rax,%rax
je 1c3fc""")
    block(handler, 0x1c424, "call *0x5ae3ee(%rip)")
    dominates(handler, 0x1c424, (0x1c3a1, 0x1c3fc))
    block(code(0x1a740), 0x1a7b8, """sub %rdx,%r14
jne 1a7e7
mov %rdx,%r14
movq $0x3,(%rbx)
mov 0x18(%rbx),%rdi
call *0x5afeef(%rip)
test %rax,%rax
je 1a7f4""")
    block(code(0x1a6f0), 0x1a717, """mov %rdi,%rbx
mov 0x18(%rdi),%rdi
call *0x5b068c(%rip)
test %rax,%rax
je 1a72b
pop %rbx
ret
movq $0x2,(%rbx)""")
    if not image.names[0x1d0e0].endswith("5Write5write"):
        raise ValueError("different response writer")
    writer = code(0x1ac10)
    block(writer, 0x1ac60, "lea 0x2479(%rip),%r12")
    for pc, dest in ((0x1ac8c, 0x1acb0), (0x1ad0f, 0x1ad30)):
        block(writer, pc, f"mov %r15,%rdi\ncall 1a6f0\ntest %rax,%rax\nje {dest:x}")
    writer_paths(writer, {0x1acc4: "call *%r12", 0x1ad43: "call *%r12"},
                 {(0x1ac97, 0x1acb0), (0x1ad1a, 0x1ad30)}, 0x1a6f0)
    print(f"{sites} inference sites match; checked absolute timer arguments, retry and output guards")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("prior", type=Path)
    cli.add_argument("binary", type=Path)
    args = cli.parse_args()
    check(args.prior, args.binary)
