"""Verify both deadlines and the first-write guard in the split-deadline service."""
import argparse
from pathlib import Path

from check_absolute_poll import SERVICE as PREVIOUS
from check_cache import instructions
from check_generation_value import forwarded
from check_response_release import writer_paths
from check_timed_poll import dominates
from check_wipe import block
from compare_response_decoder import Image, compare_inference

SERVICE = "a1fcc5d0d0896bbf09f598e5a5e2cfc7e76533edac1fe7fb90f36285c356b693"


def check(prior, binary):
    image = Image(binary, SERVICE)
    sites = compare_inference(Image(prior, PREVIOUS), image)

    def code(address, kind="t"):
        return instructions(binary, image.names[address], kind)

    # The stream and producer closure receive the same fresh session cell.
    session = code(0x14d80)
    block(session, 0x15705, "lea 0x228(%rsp),%r15")
    block(session, 0x15884, "call *0x5b4cfe(%rip)")
    if not image.names[image.slots[0x5ca588]].endswith("16slice_index_fail"):
        raise ValueError("different panic edge")
    dominates(session, 0x15996, (0x15705, 0x1570d), (0x15884,))
    forwarded({k:v for k,v in session.items() if 0x1570d<=k<=0x15996},
              0x15996, "r15", "r15", 0)
    block(session, 0x15900, "movq $0x0,0x228(%rsp)")
    block(session, 0x15996, "mov %r15,0x11358(%rsp)")
    block(session, 0x159e4, "lea 0x2e0(%rsp),%rcx\nlea 0x228(%rsp),%r8\ncall 14120")
    protocol = code(0x14120)
    forwarded(protocol, 0x14747, "r8", "rax", 0x50-0x9b8-48, 0x142a1)
    forwarded(protocol, 0x147e8, "rcx", "rdx", 0x68-0x9b8-48, 0x142a1)
    block(protocol, 0x14747, "mov %rax,0x4f0(%rsp)")
    block(protocol, 0x147e8, "call 1b990")
    block(protocol, 0x14809, "lea 0x4d8(%rsp),%rdi\ncall 1a6f0")
    arm = code(0x213d0, "T")
    block(arm, 0x213d5, """mov %rdi,%rbx
lea 0x8(%rsp),%rdi
mov $0x1,%esi
call *0x5a9228(%rip)
cmpl $0x1,0x8(%rsp)
jne 213fe""")
    block(arm, 0x213fe, """mov $0xb4,%eax
add 0x10(%rsp),%rax
jo 21457
mov %rax,%rcx
inc %rcx
jo 21460
cmpb $0x0,(%rbx)
je 21433""")
    block(arm, 0x21433, """mov 0x18(%rsp),%rdx
movq $0x1,(%rbx)
mov %rax,0x8(%rbx)
mov %rdx,0x10(%rbx)
mov %rcx,0x18(%rbx)
mov %rdx,0x20(%rbx)""")

    for entry, field, error in ((0x21480, 8, 0x2148e), (0x213a0, 24, 0x213ae)):
        block(code(entry, "T"), entry, f"""cmpl $0x1,(%rdi)
jne {error:x}
add ${field:#x},%rdi
jmp 21320""")
    timer = code(0x21320)
    block(timer, 0x21329, """mov %rdi,%rbx
lea 0x8(%rsp),%rdi
mov $0x1,%esi
mov $0x1,%edx
mov %rbx,%rcx
call *0x5a9134(%rip)
cmpl $0x1,0x8(%rsp)
jne 21383
lea 0x8(%rsp),%r14
lea 0xbf9(%rip),%r15""")
    block(timer, 0x21360, """mov 0xc(%rsp),%edi
cmp $0x4,%edi
jne 2138f
mov %r14,%rdi
mov $0x1,%esi
mov $0x1,%edx
mov %rbx,%rcx
call *%r15
cmpb $0x0,0x8(%rsp)
jne 21360
xor %eax,%eax""")
    for slot, suffix in ((0x5ca610, "clock_gettime"), (0x5ca478, "clock_nanosleep"),
                         (0x5cabc8, "clock_nanosleep"), (0x5ca818, "poll")):
        if not image.names[image.slots[slot]].endswith(suffix):
            raise ValueError(f"different timer or poll helper at {slot:x}")
    for slot, target in ((0x5cadb8, 0x21480), (0x5caa50, 0x213a0), (0x5ca478, 0x21f50),
                         (0x5ca6c0, 0x213d0)):
        if image.slots[slot] != target:
            raise ValueError(f"different deadline binding at {slot:x}")
    # Forward the two scalar flags and the selected timespec to Linux.
    block(code(0x21f50, "T"), 0x21f5f, """mov %rsp,%rax
mov %esi,%edi
mov %edx,%esi
mov %rcx,%rdx
mov %rax,%rcx
call *0x5a8c56(%rip)""")
    if image.slots[0x5cabc8] != 0xa5a4d:
        raise ValueError("different libc absolute timer")
    block(code(0xa5a4d, "T"), 0xa5a4d, """cmp $0x3,%edi
je a5aae
mov %edi,%eax
sub $0x8,%rsp
mov %rdx,%r10
mov %rcx,%r11
or %esi,%eax
je a5a8a
sub $0x8,%rsp
movslq %esi,%rdx
mov %rcx,%r8
movslq %edi,%rsi
push $0x0
mov %r10,%rcx
xor %r9d,%r9d
mov $0xe6,%edi
call a5176""")
    block(code(0xa5176), 0xa5176, "jmp a515c")
    block(code(0xa515c), 0xa515c, """mov %rdi,%rax
mov %r8,%r10
mov %rsi,%rdi
mov %r9,%r8
mov %rdx,%rsi
mov 0x8(%rsp),%r9
mov %rcx,%rdx
syscall
ret""")
    block(code(0x1a740), 0x1a7b8, """sub %rdx,%r14
jne 1a7e7
mov %rdx,%r14
movq $0x3,(%rbx)
mov 0x18(%rbx),%rdi
call *0x5afeef(%rip)""")
    handler = code(0x1b990)
    forwarded(handler, 0x1c30e, "rdx", "rbx", 0x58-0x808-48)
    block(handler, 0x1c321, "mov 0x11078(%rbx),%rax\nmov %rax,0x40(%rsp)")
    # SysV preserves rbp across the generator, wipe, wait, and poll.
    block(handler, 0x1c35c, """call *0x5ae616(%rip)
mov %edx,%ebp
lea 0x190(%rsp),%rdi
mov %rbx,%rsi
mov %r12,%rdx
mov %rax,%rcx
mov 0x38(%rsp),%r8
mov %r13,%r9
call *0x5aec45(%rip)
mov $0x414,%edx
mov %r12,%rdi
xor %esi,%esi
call *0x5ae10d(%rip)""")
    for slot, suffix in ((0x5ca978, "14decode_request"), (0x5cafc8, "8generate"),
                         (0x5ca4a0, "memset"), (0x5ca840, "12encode_reply")):
        if not image.names[image.slots[slot]].endswith(suffix):
            raise ValueError("different handler helper")
    block(handler, 0x1c393, """mov 0x40(%rsp),%rdi
call *0x5aea1a(%rip)
test %rax,%rax
je 1c3fc""")
    block(handler, 0x1c3a3, """mov %eax,%ecx
and $0x3,%ecx
lea -0x2(%rcx),%edx
cmp $0x2,%edx
jb 1c3d6
test %rcx,%rcx
je 1c3d6
dec %rax
lea 0x5c0(%rsp),%rdi
mov %rax,0x5c0(%rsp)
movb $0x3,0x5b8(%rsp)
call *0x5ae0aa(%rip)
xor %eax,%eax
jmp 1c441""")
    block(handler, 0x1c3fc, """mov 0x30(%rsp),%rax
mov (%rax),%eax
mov %eax,0x5b8(%rsp)
movl $0x2000,0x5bc(%rsp)
lea 0x5b8(%rsp),%rdi
mov $0x1,%esi
xor %edx,%edx
call *0x5ae3ee(%rip)
test %eax,%eax
setns %cl
movzwl 0x5be(%rsp),%eax
test $0x2038,%eax
sete %al
and %cl,%al
mov 0x858(%rsp),%r13
and %al,%bpl
movzbl %bpl,%esi
lea 0x190(%rsp),%rdi
mov $0x10,%ecx
mov 0x48(%rsp),%rdx
call *0x5ae3d8(%rip)""")
    dominates(handler, 0x1c424, (0x1c3a1, 0x1c3fc))
    block(code(0x1a6f0), 0x1a717, """mov %rdi,%rbx
mov 0x18(%rdi),%rdi
call *0x5b032c(%rip)
test %rax,%rax
je 1a72b
pop %rbx
ret
movq $0x2,(%rbx)""")
    writer = code(0x1ac10)
    block(writer, 0x1ac60, "lea 0x2479(%rip),%r12")
    if not image.names[0x1d0e0].endswith("5Write5write"):
        raise ValueError("different physical writer")
    for pc, dest in ((0x1ac8c, 0x1acb0), (0x1ad0f, 0x1ad30)):
        block(writer, pc, f"mov %r15,%rdi\ncall 1a6f0\ntest %rax,%rax\nje {dest:x}")
    writer_paths(writer, {0x1acc4: "call *%r12", 0x1ad43: "call *%r12"},
                 {(0x1ac97, 0x1acb0), (0x1ad1a, 0x1ad30)}, 0x1a6f0)
    print(f"{sites} inference sites match. Checked both absolute targets, EINTR retry, poll and write guards.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("prior", type=Path)
    cli.add_argument("binary", type=Path)
    args = cli.parse_args()
    check(args.prior, args.binary)
