"""Verify the shared request deadline in the timed-poll service ELF."""
import argparse
from pathlib import Path

from check_borrowed_records import SERVICE as BORROWED
from check_cache import instructions
from check_generation_value import forwarded
from check_response_release import writer_paths
from check_wipe import block
from compare_response_decoder import Image, compare_inference

SERVICE = "af84d667da34b1e5088eb21bf07641255da1eeadf0e6dd169aaeef6d24f0f665"


def dominates(code, target, edge, noreturn=(), *, jump_tables=None):
    dominates_any(code, target, (edge,), noreturn, jump_tables=jump_tables)


def dominates_any(code, target, edges, noreturn=(), *, jump_tables=None):
    # Every path to the call must have taken one of the given edges. Track both
    # branch outcomes (also on paths that return before the call).
    pending = [(min(code), False)]
    seen = set()
    while pending:
        pc, passed = pending.pop()
        if (pc,passed) in seen:
            continue
        seen.add((pc,passed))
        if pc == target:
            if not passed:
                raise ValueError(f"unguarded call at {pc:x}")
            continue
        nxt, asm = code[pc]
        op, _, args = asm.partition(" ")
        if op in ("ret","ud2") or pc in noreturn:
            continue
        dests = [] if op == "jmp" else [nxt]
        if jump_tables and pc in jump_tables:
            if op != "jmp" or not args.startswith("*") or any(d not in code for d in jump_tables[pc]):
                raise ValueError("invalid indirect jump table")
            dests.extend(jump_tables[pc])
        elif op.startswith("j"):
            dests.append(int(args,16))
        pending.extend((d, passed or (pc,d) in edges) for d in dests if d in code)
    if (target,True) not in seen:
        raise ValueError("guarded call unreachable")


def check(previous, path):
    image = Image(path,SERVICE)
    def body(pc, kind="t"):
        return instructions(path,image.names[pc],kind)
    sites = compare_inference(Image(previous,BORROWED),image)
    session = body(0x14dc0)
    block(session,0x15742,"lea 0x40(%rsp),%r15")
    block(session,0x158b8,"call *0x5b5cda(%rip)")
    if not image.names[image.slots[0x5cb598]].endswith("16slice_index_fail"):
        raise ValueError("different bounds panic")
    dominates(session,0x159cc,(0x15742,0x15747),(0x158b8,))
    forwarded({k:v for k,v in session.items() if 0x15747<=k<=0x159cc},
              0x159cc,"r15","r15",0)
    block(session,0x1593a,"movl $0xffffffff,0x48(%rsp)")
    block(session,0x158d2,"mov %ebp,0x24(%rsp)")
    block(session,0x159cc,"mov %r15,0x11348(%rsp)\nlea 0x24(%rsp),%rax\nmov %rax,0x11350(%rsp)")
    block(session,0x15a16,"lea 0x2d0(%rsp),%rcx\nlea 0x40(%rsp),%r8\ncall 14160")
    protocol = body(0x14160)
    block(protocol,0x142e1,"jmp *0x5b7099(%rip)")
    if not image.names[image.slots[0x5cb380]].endswith("8protocol6failed"):
        raise ValueError("different failure tail")
    forwarded(protocol,0x14787,"r8","rax",0x50-0x9b8-48,0x142e1)
    forwarded(protocol,0x14828,"rcx","rdx",0x68-0x9b8-48,0x142e1)
    block(protocol,0x146f7,"lea 0xc0(%rsp),%rdi\nmov $0x43d,%esi\ncall 149a0")
    alloc = body(0x149a0)
    block(alloc,0x149a4,"mov %rsi,%rbx\nmov %rdi,%r14")
    block(alloc,0x149be,"test %rax,%rax\nje 149d6\nmov %rbx,(%r14)\nmov %rax,0x8(%r14)\nmov %rbx,0x10(%r14)")
    block(protocol,0x1475e,"""mov 0xd0(%rsp),%r14
mov %rbp,0x4e8(%rsp)
movq $0x0,0x4d8(%rsp)
mov %r14,0x4e0(%rsp)
mov 0x50(%rsp),%rax
mov %rax,0x4f0(%rsp)""")
    # The shared deadline pointer is at +24 of the stream wrapper and
    # +0x11078 of the producer. The adjacent producer field is the FD pointer.
    assert 0x11348-0x2d0 == 0x11078 and 0x4f0-0x4d8 == 24
    read = body(0x1a770)
    block(read,0x1a791,"""mov 0x8(%rdi),%r14
mov %rdi,%rbx
mov 0x10(%rdi),%rdi
cmp %r14,%rdx
cmovae %r14,%rdx
mov %rdx,%r15
call *0x5b0b74(%rip)
test $0x1,%al
jne 1a7dd
cmp %rdx,%r15
jae 1a7e8""")
    block(read,0x1a7e8,"""sub %rdx,%r14
jne 1a817
mov %rdx,%r14
movq $0x3,(%rbx)
mov 0x18(%rbx),%rdi
call *0x5b1277(%rip)
test %rax,%rax
je 1a824""")
    block(read,0x1a817,"movq $0x0,(%rbx)\nmov %r14,0x8(%rbx)\njmp 1a82e")
    block(read,0x1a824,"movq $0x1,(%rbx)")
    arm = body(0x21500,"T")
    block(arm,0x21505,"""mov %rdi,%rbx
call *0x5aa8f2(%rip)
mov %rax,(%rsp)
mov %edx,0x8(%rsp)
mov %rsp,%rdi
mov $0xb4,%esi
xor %edx,%edx
call *0x5aa3da(%rip)
cmp $0xffffffff,%edx
je 2153f
cmpl $0xffffffff,0x8(%rbx)
je 2155c""")
    block(arm,0x2155c,"mov %rax,(%rbx)\nmov %edx,0x8(%rbx)\nxor %eax,%eax")
    wait = body(0x21570,"T")
    block(wait,0x21570,"""cmpl $0xffffffff,0x8(%rdi)
je 215e0
push %r15
push %r14
push %r12
push %rbx
push %rax
mov %rdi,%rbx
call *0x5aa879(%rip)
mov %rbx,%rdi
mov %rax,%rsi
call *0x5aa6a5(%rip)
cmp $0xffffffff,%edx
je 215d2
lea 0x60a51(%rip),%r14
lea 0x4f4ea(%rip),%r15
lea 0x4f4a3(%rip),%r12
jmp 215c9""")
    block(wait,0x215b0,"""mov %rax,%rdi
mov %edx,%esi
call *%r14
call *%r15
mov %rbx,%rdi
mov %rax,%rsi
call *%r12
cmp $0xffffffff,%edx
je 215d2
test %rax,%rax
jne 215b0
test %edx,%edx
jne 215b0
xor %eax,%eax""")
    block(body(0x70a90,"T"),0x70a90,"mov $0x1,%edi\njmp 71cf0")
    block(body(0x71cf0),0x71cfd,"call *0x5598f5(%rip)")
    handler = body(0x1b9c0)
    forwarded(handler,0x1c33e,"rdx","rbx",0x58-0x808-48)
    block(handler,0x1c351,"mov 0x11078(%rbx),%rax\nmov %rax,0x40(%rsp)\nmov 0x11080(%rbx),%rax\nmov %rax,0x30(%rsp)")
    block(handler,0x1c369,"""lea 0x1a0(%rsp),%r12
mov $0x414,%edx
mov %r12,%rdi
xor %esi,%esi
call *0x5af12f(%rip)
mov $0x41c,%esi
mov %rbp,%rdi
mov %r12,%rdx
call *0x5af5ee(%rip)
mov %edx,%ebp
lea 0x190(%rsp),%rdi
mov %rbx,%rsi
mov %r12,%rdx
mov %rax,%rcx
mov 0x38(%rsp),%r8
mov %r13,%r9
call *0x5afc0d(%rip)
mov $0x414,%edx
mov %r12,%rdi
xor %esi,%esi
call *0x5af0ed(%rip)
mov 0x40(%rsp),%rdi
call *0x5af0ca(%rip)
test %rax,%rax
je 1c42c""")
    block(handler,0x1c42c,"""mov 0x30(%rsp),%rax
mov (%rax),%eax
mov %eax,0x5b8(%rsp)
movl $0x2000,0x5bc(%rsp)
lea 0x5b8(%rsp),%rdi
mov $0x1,%esi
xor %edx,%edx
call *0x5af3c6(%rip)""")
    block(handler,0x1c406,"xor %eax,%eax\njmp 1c471")
    block(handler,0x1c45a,"""test %eax,%eax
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
call *0x5af3b0(%rip)""")
    dominates(handler,0x1c454,(0x1c3d1,0x1c42c))
    block(handler,0x1baf1,"call 1a770")
    block(handler,0x1c690,"call 1ac40")
    release = body(0x1a720)
    block(release,0x1a720,"push %rbx\nmov (%rdi),%rax\ncmp $0x1,%rax\nje 1a747\ncmp $0x2,%eax\nje 1a762")
    block(release,0x1a747,"""mov %rdi,%rbx
mov 0x18(%rdi),%rdi
call *0x5b0d44(%rip)
test %rax,%rax
je 1a75b
pop %rbx
ret
movq $0x2,(%rbx)""")
    writer = body(0x1ac40)
    block(writer,0x1ac90,"lea 0x2479(%rip),%r12")
    for pc,nxt in ((0x1acbc,0x1ace0),(0x1ad3f,0x1ad60)):
        block(writer,pc,f"mov %r15,%rdi\ncall 1a720\ntest %rax,%rax\nje {nxt:x}")
    writer_paths(writer,{0x1acf4:"call *%r12",0x1ad73:"call *%r12"},
                 {(0x1acc7,0x1ace0),(0x1ad4a,0x1ad60)},0x1a720)
    for slot,target in ((0x5cba78,0x21500),(0x5cb498,0x21570),(0x5cbe00,0x70a90),
                        (0x5cbc38,0x70a50),(0x5cb900,0x70a10)):
        if image.slots[slot] != target:
            raise ValueError("different deadline helper")
    for addr,suffix in ((0x81ff0,"5sleep"),(0x70a50,"22checked_duration_since"),
                        (0x70a90,"7Instant3now"),(0x1d110,"5Write5write"),
                        (image.slots[0x5cb4b0],"memset"),(image.slots[0x5cb980],"14decode_request"),
                        (image.slots[0x5cb848],"12encode_reply"),(image.slots[0x5cb5f8],"clock_gettime"),
                        (image.slots[0x5cb820],"poll"),(image.slots[0x5cbfc0],"8generate")):
        if not image.names[addr].endswith(suffix):
            raise ValueError("different linked syscall or inference helper")
    print(f"{sites} inference sites match; shared 180-second deadline guards poll and response writes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("borrowed",type=Path)
    parser.add_argument("service",type=Path)
    args = parser.parse_args()
    check(args.borrowed,args.service)
