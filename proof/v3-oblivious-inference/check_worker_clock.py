"""Projected musl costs for the enrolled worker's CLOCK_MONOTONIC sample.

Charge the service ELF's clock dispatcher, lazy-init stub and errno helpers.
The ELF symbol lookup, external vDSO and kernel each have a separate boundary.
"""
from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_wipe import block
from check_sqrt import output


def checked_blocks(body, parts):
    """Validate every instruction, its outgoing branch and the fallthrough."""
    pc = min(body)
    sizes = []
    for start, lines in parts:
        assert pc == start
        pc = block(body, start, lines)
        sizes.append(len(lines.splitlines()))
    assert pc == body[max(body)][0]
    return sizes


def check_armed_sample(image, deadline, wrapper):
    # The constructor starts the Armed OnceLock at 3. Reading a target
    # requires state 0. Its typed initializer receives lock base self+8.
    new = instructions(image.path, "12PollDeadline3new", "T")
    arm = instructions(image.path, "12PollDeadline3arm", "T")
    block(new,0x2aa48,"movb $0x0,0x78(%rbx)\nmovl $0x3,0x70(%rbx)")
    block(deadline,0x2a5ac,"mov 0x70(%rsi),%eax\ntest %eax,%eax\nje 2a5cc")
    block(arm,0x2a9d7,"add $0x8,%r14\nlea 0x20(%rsp),%rsi\nmov %r14,%rdi\ncall c80f")
    init_name=image.names[0xc80f]
    assert "5ArmedE10initialize" in init_name
    init=instructions(image.path,init_name,"t")
    block(init,0xc80f,"mov 0x68(%rdi),%eax\ntest %eax,%eax\njne c817")
    block(arm,0x2a6a2,"mov %rdi,%r14\nlea 0x20(%rsp),%rdi\nmov $0x1,%esi")
    assert indirect_target(image,arm[0x2a6af])==min(wrapper)
    block(arm,0x2a6b5,"cmpb $0x0,0x20(%rsp)\nje 2a6d7")
    # Enumerate every path before the successful clock branch. Both other
    # exits tail-call error constructors and cannot publish an Armed value.
    pending=[(min(arm),False)]
    seen=set()
    exits=set()
    while pending:
        pc,called=pending.pop()
        if (pc,called) in seen:
            continue
        seen.add((pc,called))
        nxt,op=arm[pc]
        if pc==0x2a6d7 or op.startswith("jmp *"):
            exits.add((pc,called))
        elif op.startswith("j"):
            pending.append((int(op.split()[1],16),called))
            if not op.startswith("jmp "):
                pending.append((nxt,called))
        else:
            if op.startswith("call "):
                assert pc==0x2a6af
                called=True
            pending.append((nxt,called))
    assert exits=={(0x2a69c,False),(0x2a6d1,True),(0x2a6d7,True)}
    # The linked data slot is local and only referenced directly by the
    # dispatcher load and the initializer's compare-exchange. The latter
    # replaces cgt_init with the mapped vDSO entry or null, even in a race.
    assert 0x5ddb70 not in image.slots.values()
    references=[int(line.split(":")[0].strip(),16)
                for line in output("objdump","-dw",image.path).splitlines()
                if "# 5ddb70 " in line]
    assert references==[0xb2fff,0xb3033]


def routes(image, deadline, wrapper):
    check_armed_sample(image, deadline, wrapper)
    entry = instructions(image.path, " __clock_gettime", "t")
    initializer = instructions(image.path, " cgt_init", "t")
    result = instructions(image.path, " __syscall_ret", "t")
    errno = instructions(image.path, " __errno_location", "T")
    block(deadline,min(deadline)+0x34,"lea 0x8(%rsp),%rdi\nmov $0x1,%esi")
    block(wrapper,min(wrapper),"""push %rbx
sub $0x10,%rsp
mov %esi,%eax
mov %rdi,%rbx
mov %rsp,%rsi
mov %eax,%edi""")
    assert indirect_target(image,wrapper[min(wrapper)+0xf]) == min(entry)
    assert image.slots[0x5ddb70] == min(initializer)
    for address, value in ((0xc3fdb,b"__vdso_clock_gettime\0"),(0xc3ff0,b"LINUX_2.6\0")):
        assert image.data(".rodata",address,len(value)) == value
    assert image.names[0xb3689] == "__vdsosym"
    init, found, missing = checked_blocks(initializer, [
        (0xb2fd6,"""push %r12
mov %rsi,%r12
lea 0x10ff9(%rip),%rsi
push %rbp
mov %edi,%ebp
lea 0x11004(%rip),%rdi
sub $0x8,%rsp
call b3689
mov %rax,%rdx
lea -0x29(%rip),%rax
lock cmpxchg %rdx,0x52ab68(%rip)
test %rdx,%rdx
je b301b"""),
        (0xb300d,"""add $0x8,%rsp
mov %r12,%rsi
mov %ebp,%edi
pop %rbp
pop %r12
jmp *%rdx"""),
        (0xb301b,"""add $0x8,%rsp
mov $0xffffffda,%eax
pop %rbp
pop %r12
ret""")])
    errslot, = checked_blocks(errno, [(0xabcd3,"mov %fs:0x0,%rax\nadd $0x34,%rax\nret")])
    classify, ok, err = checked_blocks(result, [
        (0xabfb5,"cmp $0xfffffffffffff000,%rdi\nja abfc2"),
        (0xabfbe,"mov %rdi,%rax\nret"),
        (0xabfc2,"""sub $0x18,%rsp
mov %rdi,0x8(%rsp)
call abcd3
mov 0x8(%rsp),%rdi
neg %edi
mov %edi,(%rax)
mov $0xffffffffffffffff,%rax
add $0x18,%rsp
ret""")])
    head, vdso, negative, syscall, enosys, _, invalid, ordinary, convert, end = checked_blocks(entry, [
        (0xb3028,"""push %rbp
mov %rsi,%rbp
push %rbx
mov %edi,%ebx
sub $0x8,%rsp
mov 0x52ab36(%rip),%rax
test %rax,%rax
je b304a"""),
        (0xb303f,"call *%rax\ntest %eax,%eax\nje b309a"),
        (0xb3045,"cmp $0xffffffea,%eax\nje b3084"),
        (0xb304a,"movslq %ebx,%rdi\nmov $0xe4,%eax\nmov %rbp,%rsi\nsyscall\ncmp $0xffffffda,%eax\njne b3092"),
        (0xb305c,"mov $0xffffffffffffffea,%rdi\ntest %ebx,%ebx\njne b3095"),
        # Only CLOCK_REALTIME (0) can reach this second syscall.
        (0xb3067,"""mov $0x60,%eax
xor %esi,%esi
mov %rbp,%rdi
syscall
imul $0x3e8,0x8(%rbp),%eax
cltq
mov %rax,0x8(%rbp)
xor %eax,%eax
jmp b309a"""),
        (0xb3084,"mov $0xffffffffffffffea,%rdi\ncall abfb5\njmp b309a"),
        (0xb3092,"movslq %eax,%rdi"),
        (0xb3095,"call abfb5"),
        (0xb309a,"add $0x8,%rsp\npop %rbx\npop %rbp\nret")])
    success = {}
    errors = {}
    for route, prefix, has_vdso in (
            ("CachedVdso",head,True), ("ColdVdso",head+init+found,True),
            ("CachedMissing",head,False), ("ColdMissing",head+init+missing+vdso+negative,False)):
        if has_vdso:
            success[route] = prefix+vdso+end
            prefix += vdso+negative
            errors[(route,"VdsoInvalid")] = prefix+invalid+classify+err+errslot+end
        shared = prefix+syscall+convert+classify+end
        success[route+"Syscall"] = shared+ordinary+ok
        # EINTR is an ordinary terminal errno. ENOSYS becomes EINVAL for
        # clock id 1. Neither edge jumps back to issue another syscall.
        errors[(route,"SyscallErr")] = shared+ordinary+err+errslot
        errors[(route,"SyscallEnosys")] = shared+enosys+err+errslot
    return success, errors
