"""Bind glibc memory-call targets and arguments in the bounded tokenizer."""
import re

from check_record_address_flow import register
from check_sqrt import output
from check_wipe import block


def resolver_slots(image):
    rows = re.findall(r"^([0-9a-f]+)\s+\S+\s+R_X86_64_IRELATIVE\s+([0-9a-f]+)$",
                      output("readelf", "-Wr", image.path), re.M)
    return {int(slot,16): image.names.get(int(target,16)) for slot,target in rows}


def slot(body, offset, instruction, resolvers, expected):
    pc = min(body)+offset
    end, op = body[pc]
    match = re.fullmatch(instruction, op)
    if not match or resolvers.get(end+int(match[1],16)) != expected:
        raise ValueError(f"wrong memory routine at {offset:#x}: {op}")


def preserved(body, start, end, name):
    """Check the callee-saved register between its definition and last use."""
    assert name in ("rbp","rbx","r12","r13","r14","r15")
    base = min(body)
    for pc, (_, op) in body.items():
        if not base+start <= pc < base+end or "nop" in op:
            continue
        mnemonic, _, args = op.partition(" ")
        if mnemonic in ("call","cmp","cmpb","cmpl","test","push") or mnemonic.startswith("j"):
            continue
        dst = args.split(",")[-1]
        if dst.startswith("%") and register(dst) == name:
            raise ValueError(f"redefined %{name} at {pc-base:#x}")


def check_emission(body, resolvers):
    b = min(body)
    # Six saved registers and 0x39a8 bytes of locals put the first stack
    # argument (the caller's output pointer) at RSP+0x39e0.
    block(body,b,"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x1000,%rsp
movq $0x0,(%rsp)
sub $0x1000,%rsp
movq $0x0,(%rsp)
sub $0x1000,%rsp
movq $0x0,(%rsp)
sub $0x9a8,%rsp""")
    ordinary = [op for pc,(_,op) in body.items() if b+0x3e <= pc <= b+0xbdb]
    assert not any(op.startswith(("push","pop","enter","leave")) or op.endswith(",%rsp") for op in ordinary)
    assert [op for op in ordinary if op.startswith("call *")] == [
        body[b+i][1] for i in (0x7b,0x15c,0x68c,0x6e3,0xb6a,0xb92,0xbb6)]
    for offset in (0x7b,0x15c,0x68c):
        slot(body,offset,r"call \*(-?0x[0-9a-f]+)\(%rip\)",resolvers,"memset_ifunc")
    slot(body,0x6e3,r"call \*(-?0x[0-9a-f]+)\(%rip\)",resolvers,"__new_memcpy_ifunc")
    slot(body,0xb59,r"mov (-?0x[0-9a-f]+)\(%rip\),%rbx",resolvers,"memset_ifunc")
    preserved(body,0xb60,0xbb6,"rbx")
    # Initialize and clear exactly the same three local arrays.
    for loc, offset, size in ((0x69,0x2958,2088),(0x14a,0x3180,2088)):
        block(body,b+loc,f"lea {offset:#x}(%rsp),%r12\nmov ${size:#x},%edx\nmov %r12,%rdi\nxor %esi,%esi")
    block(body,b+0x678,"lea 0x8b0(%rsp),%rbp\nxor %ebx,%ebx\nmov $0x414,%edx\nmov %rbp,%rdi\nxor %esi,%esi")
    block(body,b+0x202,"mov 0x39e0(%rsp),%r14")
    preserved(body,0x20a,0x6e3,"r14")
    preserved(body,0x680,0xb6a,"rbp")
    block(body,b+0x6d8,"mov $0x414,%edx\nmov %r14,%rdi\nmov %rbp,%rsi")
    block(body,b+0xb60,"mov $0x414,%edx\nmov %rbp,%rdi\nxor %esi,%esi\ncall *%rbx")
    for loc, offset in ((0xb80,0x3180),(0xba4,0x2958)):
        block(body,b+loc,f"mov $0x828,%edx\nlea {offset:#x}(%rsp),%r12\nmov %r12,%rdi\nxor %esi,%esi\ncall *%rbx")


def check_ordering(body, resolvers):
    b = min(body)
    for offset, reg in ((0x3f,"r12"),(0x2bd,"r14")):
        slot(body,offset,rf"mov (-?0x[0-9a-f]+)\(%rip\),%{reg}",resolvers,"memset_ifunc")
    assert [op for _,op in body.values() if op.startswith("call *")] == [
        "call *%r12","call *%r12","call *%r14","call *%r14"]
    preserved(body,0x46,0x75,"r12")
    preserved(body,0x2c4,0x2e3,"r14")
    block(body,b+0x35,"lea 0x560(%rsp),%r15")
    preserved(body,0x3d,0x50,"r15")
    block(body,b+0x46,"mov $0xc78,%edx\nmov %r15,%rdi\nxor %esi,%esi\ncall *%r12")
    block(body,b+0x69,"lea 0x38(%rsp),%rdi\nmov $0x528,%edx\nxor %esi,%esi\ncall *%r12")
    block(body,b+0x22a,"lea 0x38(%rsp),%rbx")
    preserved(body,0x22f,0x2c4,"rbx")
    block(body,b+0x2b3,"mov $0x528,%edx\nmov %rbx,%rdi\nxor %esi,%esi")
    block(body,b+0x2d1,"mov $0xc78,%edx\nlea 0x560(%rsp),%rbx\nmov %rbx,%rdi\nxor %esi,%esi\ncall *%r14")


def check_added(added, window, resolvers):
    # One 262-byte local window per public input position. Its 261-byte
    # initial copy starts at the allocation base, regardless of the offset.
    a, w = min(added), min(window)
    block(added,a+0x11,"mov %rcx,%r14\nmov %rdx,%r12\nmov %rsi,%r13\nmov %rdi,%rbp")
    block(added,a+0x1d,"lea 0x12(%rsp),%r15\nxor %ebx,%ebx\nmov $0x106,%edx\nmov %r15,%rdi\nxor %esi,%esi")
    block(added,a+0x34,f"mov %rbp,%rdi\nmov %r13,%rsi\nmov %r12,%rdx\nmov %r15,%rcx\ncall {w:x}")
    block(added,a+0xbd,"mov $0x106,%edx\nlea 0x12(%rsp),%r15\nmov %r15,%rdi\nxor %esi,%esi")
    for offset in (0x2e,0xcc):
        slot(added,offset,r"call \*(-?0x[0-9a-f]+)\(%rip\)",resolvers,"memset_ifunc")
    end, = (nxt for nxt, op in window.values() if op == "ret")
    block(window,w+7,f"cmp $0x105,%rsi\njne {end:x}\nmov %rcx,%rbx\nmov %rdx,%r14\nmov %rdi,%rax\nmov $0x105,%edx\nmov %rcx,%rdi\nmov %rax,%rsi")
    slot(window,0x28,r"call \*(-?0x[0-9a-f]+)\(%rip\)",resolvers,"__new_memcpy_ifunc")


def check_preparation_input(read, selected, resolvers):
    r,s = min(read),min(selected)
    block(read,r+0x11,"mov %rcx,%r14\nmov %rdx,%r15\nmov %rsi,%r12\nmov %rdi,%rbx\nmov $0x414,%edx\nmov %rcx,%rdi\nxor %esi,%esi")
    slot(read,0x27,r"call \*(-?0x[0-9a-f]+)\(%rip\)",resolvers,"memset_ifunc")
    block(read,r+0x4c,"lea 0x18(%rsp),%rdi")
    slot(read,0x51,r"mov (-?0x[0-9a-f]+)\(%rip\),%r15",resolvers,"memset_ifunc")
    block(read,r+0x58,"mov $0x414,%edx\nxor %esi,%esi\ncall *%r15\nlea 0x433(%rsp),%r12\nmov $0x105,%edx\nmov %r12,%rdi\nxor %esi,%esi\ncall *%r15")
    block(read,r+0x81,f"""movq $0x1,(%rsp)
mov %rsp,%rsi
mov $0x105,%ecx
mov $0x105,%r9d
mov %rbx,%rdi
mov %r14,%rdx
lea 0x18(%rsp),%r8
push $0x105
push %r12
call {s:x}""")


def check_preparation(read, selected, resolvers):
    check_preparation_input(read, selected, resolvers)
    s = min(selected)
    block(selected,s+0x11,f"""mov %r9,%rbp
mov %r8,0x40(%rsp)
mov %rcx,%r15
mov %rsi,%rbx
mov %rdi,%r13
test %rcx,%rcx
mov %rdx,0x50(%rsp)
je {s+0x42:x}
mov %rdx,%rax
lea 0x0(,%r15,4),%rdx
mov %rax,%rdi
xor %esi,%esi""")
    for offset in (0x3c,0x4e9,0x501,0x521):
        slot(selected,offset,r"call \*(-?0x[0-9a-f]+)\(%rip\)",resolvers,"memset_ifunc")
    block(selected,s+0x42,"mov 0xd8(%rsp),%r14\nmov 0xd0(%rsp),%r9")
    block(selected,s+0x75,f"mov 0x40(%rsp),%rbx\nje {s+0xe8:x}")
    # The admitted formatter and canonical dummy succeed. On their path the
    # output is cleared at entry only; both scratch regions are wiped on exit.
    block(selected,s+0x4ab,f"jmp {s+0x4dd:x}")
    block(selected,s+0x4dd,"shl $0x2,%rbp\nmov %rbx,%rdi\nxor %esi,%esi\nmov %rbp,%rdx")
    block(selected,s+0x4ef,f"test %r14,%r14\nje {s+0x507:x}\nmov 0xd0(%rsp),%rdi\nxor %esi,%esi\nmov %r14,%rdx")
    block(selected,s+0x507,f"test %r15,%r15\nje {s+0x527:x}\ncmpb $0x0,0x0(%r13)\nje {s+0x527:x}")
    for lo,hi in ((0x7c,0x97),(0x46e,0x4ad)):
        for reg in ("rbp","rbx","r13","r14","r15"):
            preserved(selected,lo,hi,reg)
