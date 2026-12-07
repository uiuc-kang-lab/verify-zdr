"""Check the compiled genuine producer from the authenticated response to the private write."""
import argparse
import json
import re
import struct
from pathlib import Path

from check_uniform_decode import check_selection
from check_uniform_qualification import check_body, routine
from check_wipe import block
from compare_response_decoder import Image


CLIENT = "511e798df653ce798ed7c5df9787e998bae7de8cb72f21952d1c853040c81d94"

JOINED_CLIENT = "0540082c945d0dd708e138da3ec93cfbc638725abe6dae0284a4c188439fc09b"


DIRECT_CLIENT = "f9550dd6511e341c7745272b60d0467ba2779dbeb10ab2cd2663ff69d57933be"


def check_file_write_all(image, write):
    """Count user instructions from File::write_all entry through its normal ret.

    The 17-byte input and call site are checked by check(). The pinned client
    revisions link the same Rust and libc write routines at the same offsets.
    Each count below checks the operands and control targets in a contiguous
    instruction span. Calls, returns and each syscall are included. Kernel
    work, signal handlers, kernel restarts that re-enter the syscall instruction,
    and cancellation unwinding are outside these paths.
    """
    from check_cache import instructions

    def code(name, kind="t"):
        return instructions(image.path, name, kind)

    def span(body, offset, stop, lines):
        entry = min(body)
        if block(body, entry + offset, lines) != entry + stop:
            raise ValueError("different framed write block extent")
        return len(lines.splitlines())

    # File pointer loaded into r13 by write_all, and indirect callees used
    # on the normal and interrupted routes. Verify every relocation involved.
    file_entry = image.slots[0xeabec8]
    file_name = image.names[file_entry]
    if not file_name.endswith("5Write5write") or "2fsNtB5_4File" not in file_name:
        raise ValueError("different private File::write implementation")
    file = code(file_name, "T")
    libc = code(" __libc_write")
    wrap = code(" __syscall_cancel")
    cancel = code(" __internal_syscall_cancel")
    arch = code(" __syscall_cancel_arch")
    errno_location = code(" __errno_location")
    get_os = code("12os_functions16get_os_functions", "T")
    set_os = code("12os_functions13set_functions19set_functions_inner", "T")
    targets = {0xeac398:min(libc), 0xeabcf8:min(errno_location),
               0xeabe60:min(get_os), 0xeabd08:min(set_os)}
    # These cells select the single registered Rust OS-error table. The
    # first -EINTR can install it; the subsequent get must see that table.
    if (min(write) != 0xa7e350 or file_entry != min(file) or file_entry != 0xd5c950
            or min(libc) != 0xde9a50 or min(wrap) != 0xdb5220
            or min(cancel) != 0xdb51a0 or min(arch) != 0xdb91a0
            or any(image.slots.get(slot) != target for slot,target in targets.items())
            or image.slots.get(0xeabd00) != 0xeb5460):
        raise ValueError("different framed write routine or relocation")
    # A Linux os_error is encoded as (errno << 32) | 2. The read-only
    # signed jump-table entry for tag two must dispatch to the OS predicate.
    lea_end, lea = write[min(write) + 0x27]
    relative = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%r12", lea)
    if not relative:
        raise ValueError("missing write error jump table")
    jump_base = lea_end + int(relative[1],16)
    retry_table_disp = jump_base - write[min(write) + 0x49][0]
    offset, = struct.unpack("<i",image.data(".rodata",jump_base + 2*4,4))
    interrupted_entry = image.slots[0xea4f00 + 0x10]
    if (jump_base + offset != min(write) + 0x30
            or not image.names[interrupted_entry].endswith("4unix14is_interrupted")
            or image.data(".text",interrupted_entry,7) != bytes.fromhex("83 ff 04 0f 94 c0 c3")):
        raise ValueError("different framed write EINTR dispatch")
    # cmp $4,%edi; sete %al; ret at the relocated predicate.
    interrupted_predicate = 3

    setup = span(write, 0x0, 0x30, f"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x18,%rsp
test %rdx,%rdx
je a7e447
mov %rdx,%rbx
mov %rsi,%r14
mov %rdi,%r15
mov 0x42db51(%rip),%r13
lea {jump_base - lea_end:#x}(%rip),%r12
jmp a7e3b9""")
    remaining = span(write, 0x60, 0x69, """test %rbx,%rbx
je a7e447""")
    attempt = span(write, 0x69, 0x7b, """mov %r15,%rdi
mov %r14,%rsi
mov %rbx,%rdx
call *%r13
cmp $0x1,%rax
jne a7e3f0""")
    advance = span(write, 0xa0, 0xb5, """test %rdx,%rdx
je a7e45b
mov %rbx,%rax
sub %rdx,%rax
jb a7e464
add %rdx,%r14
mov %rax,%rbx
jmp a7e3b0""")
    finish = span(write, 0xf7, 0x10b, """xor %edx,%edx
mov %rdx,%rax
add $0x18,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")
    tag = span(write, 0x7b, 0x89, """mov %edx,%eax
and $0x3,%eax
movslq (%r12,%rax,4),%rax
add %r12,%rax
jmp *%rax""")
    retry = span(write, 0x30, 0x60, f"""mov %r13,%r12
mov %rdx,%r13
shr $0x20,%r13
mov %rdx,%rbp
call *0x42dacd(%rip)
mov %r13d,%edi
mov %r12,%r13
lea {retry_table_disp:#x}(%rip),%r12
call *0x10(%rax)
mov %rbp,%rdx
test %al,%al
je a7e449
xchg %ax,%ax""")

    file_enter = span(file, 0x0, 0x1b, """push %rbp
mov %rsp,%rbp
push %r14
push %rbx
mov (%rdi),%edi
call *0x14fa39(%rip)
mov %rax,%rbx
mov %rax,%rdx
cmp $0xffffffffffffffff,%rax
jne d5c992""")
    file_errno = span(file, 0x1b, 0x3a, """call *0x14f387(%rip)
movslq (%rax),%rdx
mov 0x14f385(%rip),%rax
mov (%rax),%rax
lea 0x14857b(%rip),%rcx
cmp %rcx,%rax
jne d5c9a0""")
    pack = span(file, 0x3a, 0x42, """shl $0x20,%rdx
or $0x2,%rdx""")
    file_leave = span(file, 0x42, 0x50, """xor %eax,%eax
cmp $0xffffffffffffffff,%rbx
sete %al
pop %rbx
pop %r14
pop %rbp
ret""")
    install = span(file, 0x50, 0x65, """lea 0x148559(%rip),%rdi
mov %rdx,%r14
call *0x14f358(%rip)
mov %r14,%rdx
jmp d5c98a""")

    libc_write = span(libc, 0x0, 0x1b, """sub $0x10,%rsp
movslq %edi,%rdi
xor %r9d,%r9d
xor %r8d,%r8d
push $0x1
xor %ecx,%ecx
call db5220
add $0x18,%rsp
ret""")

    wrap_call = span(wrap, 0x0, 0x17, """sub $0x10,%rsp
push 0x18(%rsp)
call db51a0
pop %rdx
pop %rcx
cmp $0xfffffffffffff000,%rax
ja db5240""")
    wrap_ok = span(wrap, 0x17, 0x1c, """add $0x8,%rsp
ret""")
    wrap_error = span(wrap, 0x20, 0x38, """mov $0xffffffffffffffc8,%rdx
neg %eax
mov %eax,%fs:(%rdx)
mov $0xffffffffffffffff,%rax
add $0x8,%rsp
ret""")

    single = span(cancel, 0x0, 0x1c, """push %rbx
mov %rcx,%r10
mov %fs:0x10,%rbx
mov 0x308(%rbx),%eax
cmpb $0x0,0xffbde(%rip)
jne db5200""")
    disabled = span(cancel, 0x1c, 0x20, """test $0x1,%al
jne db5200""")
    exiting = span(cancel, 0x20, 0x24, """test $0x10,%al
jne db5200""")
    cancellable = span(cancel, 0x24, 0x56, """push %r9
lea 0x308(%rbx),%r11
mov %rcx,%r9
mov %rsi,%rcx
push %r8
mov 0x20(%rsp),%rsi
mov %rdx,%r8
mov %rdi,%rdx
mov %r11,%rdi
call db91a0
mov 0x308(%rbx),%edx
pop %rcx
pop %rsi
cmp $0xfffffffffffffffc,%rax
je db5210""")
    cancel_leave = span(cancel, 0x56, 0x58, """pop %rbx
ret""")
    fast = span(cancel, 0x60, 0x69, """mov 0x10(%rsp),%rax
syscall
pop %rbx
ret""")
    retry_cancel_check = span(cancel, 0x70, 0x78, """and $0x39,%edx
cmp $0x8,%edx
jne db51f6""")

    arch_call = span(arch, 0x0, 0x2f, """mov (%rdi),%eax
testb $0x8,(%rdi)
jne db5140
mov %rdi,%r11
mov %rsi,%rax
mov %rdx,%rdi
mov %rcx,%rsi
mov %r8,%rdx
mov %r9,%r10
mov 0x8(%rsp),%r8
mov 0x10(%rsp),%r9
mov %r11,0x8(%rsp)
syscall
ret""")

    errno_address = span(errno_location, 0x0, 0x11, """mov $0xffffffffffffffc8,%rax
add %fs:0x0,%rax
ret""")

    load_table = span(get_os, 0x0, 0xb, """mov 0x79859(%rip),%rax
mov (%rax),%rax
ret""")

    store_table = span(set_os, 0x0, 0xb, """mov 0x75ed9(%rip),%rax
mov %rdi,(%rax)
ret""")

    # Each short return advances the pointer and decreases the public
    # remaining width by exactly the kernel's count. The final successful
    # iteration takes the same path and branches from remaining to finish.
    common = attempt + file_enter + file_leave + libc_write + wrap_call + remaining
    positive = common + wrap_ok + advance
    interrupted = (common + wrap_error + errno_address + file_errno + pack + tag
                   + retry + load_table + interrupted_predicate)
    through_arch = single + disabled + exiting + cancellable + arch_call + cancel_leave
    # Prefix lengths end immediately after the relevant call or syscall in the
    # checked blocks above. No return instructions from pending calls count.
    def prefix(body, first, stop):
        base = min(body)
        return sum(base + first <= pc < base + stop for pc in body)
    to_cancel = (setup + prefix(write, 0x69, 0x75) + prefix(file, 0, 0xf)
                 + prefix(libc, 0, 0x16) + prefix(wrap, 0, 0xd))
    to_arch_syscall = (single + disabled + exiting + prefix(cancel, 0x24, 0x48)
                       + prefix(arch, 0, 0x2e))
    fast_syscall = prefix(cancel, 0x60, 0x67)
    routes = {}
    for mode, syscall_path, to_syscall, eintr_extra in (
            ("cancellable", through_arch, to_arch_syscall, retry_cancel_check),
            ("single_threaded", single + fast, single + fast_syscall, 0),
            ("cancellation_disabled", single + disabled + fast, single + disabled + fast_syscall, 0),
            ("thread_exiting", single + disabled + exiting + fast, single + disabled + exiting + fast_syscall, 0)):
        routes[mode] = dict(through_first_syscall=to_cancel + to_syscall,
                            complete=setup + positive + syscall_path + finish,
                            extra_short=positive + syscall_path,
                            extra_eintr=interrupted + syscall_path + eintr_extra)
    return dict(routes=routes, os_table_install=install + store_table)


def frame_write_instructions(costs, returns, mode, *, table_installs=0):
    """Completed 17-byte transfer, fixed libc mode, with signed Linux returns.

    table_installs counts observed or assumed registrations on EINTR. Excludes
    kernel execution, signal handlers, transparent syscall restarts, cancellation
    unwinding and other errors.
    """
    route = costs["routes"][mode]
    left = 17
    shorts = interrupts = 0
    for value in returns:
        if left == 0 or type(value) is not int:
            raise ValueError("unexpected return after frame completion or invalid write count")
        if value == -4:
            interrupts += 1
        elif 0 < value <= left:
            left -= value
            shorts += int(left != 0)
        else:
            raise ValueError("framed write did not return EINTR or a positive bounded count")
    if left or type(table_installs) is not int or not 0 <= table_installs <= interrupts:
        raise ValueError("incomplete framed write or invalid errno table install count")
    return (route["complete"] + shorts * route["extra_short"] + interrupts * route["extra_eintr"]
            + table_installs * costs["os_table_install"])


def check(binary, *, joined=False, direct=False, details=False):
    if direct and not joined:
        raise ValueError("direct writer requires joined framed sender")
    image = Image(binary, DIRECT_CLIENT if direct else (JOINED_CLIENT if joined else CLIENT))
    from check_canonical_client_roles import fixed_round_roles
    fixed_round_roles(image, uniform_decode=True, framed=True)
    if joined:
        check_joined_sender(image)
    copy = routine(image, "8Response15copy_fixed_bodyKj10_")
    select = routine(image, "14uniform_decode13select_record")
    producer = routine(image, "14uniform_decode11write_frame")
    if direct:
        from check_direct_frame_write import check_call, check_loop, negative_controls
        write = routine(image, "v3_write_private_frame")
        costs = check_loop(write)
        negative_controls(write)
    else:
        write = routine(image, "2fs4File", "5Write9write_all", "19nitro_framed_client")
        costs = check_file_write_all(image, write)
        # Keep the pinned ELF and all call targets valid while corrupting just
        # the decoded cursor advance. The native path audit must reject it.
        changed = write.copy()
        cursor = min(write) + 0xad
        changed[cursor] = (changed[cursor][0], "sub %rdx,%r14")
        try:
            check_file_write_all(image, changed)
        except ValueError as error:
            if str(error) != "different instruction: sub %rdx,%r14":
                raise
        else:
            raise ValueError("framed write cursor negative control accepted")
    check_body(image, copy)
    check_selection(image, select)
    pc = block(producer, min(producer), f"""push %rbp
push %r15
push %r14
push %rbx
sub $0x28,%rsp
mov %rdx,%rbx
mov %esi,%ebp
mov %rdi,%r14
xorps %xmm0,%xmm0
movaps %xmm0,(%rsp)
mov %rsp,%r15
mov %r15,%rsi
call {min(copy):x}
and %bpl,%al
cmpb $0x0,0x20(%r14)
sete %cl
and %al,%cl
movzbl %cl,%ebp
mov %r15,%rdi
mov %ebp,%esi
call {min(select):x}
mov %bpl,0x17(%rsp)
movaps (%rsp),%xmm0
movups %xmm0,0x18(%rsp)""")
    if direct:
        after, pc = check_call(image, producer, pc, write)
    else:
        after = pc = block(producer,pc,f"""lea 0x17(%rsp),%rsi
mov $0x11,%edx
mov %rbx,%rdi
call {min(write):x}""")
    prefix = sum(addr < after for addr in producer)
    for offset in (*range(0x17, 0x28), *range(16)):
        addr = (hex(offset) if offset else "") + "(%rsp)"
        pc = block(producer, pc, f"movb $0x0,{addr}")
    block(producer, pc, "add $0x28,%rsp\npop %rbx\npop %r14\npop %r15\npop %rbp\nret")
    from check_cache import instructions
    request = instructions(image.path, "19nitro_framed_client15genuine_request", "t")
    base = min(request)
    coordinator = min(routine(image, "18genuine_checkpoint7request"))
    block(request, base+0x3db, f"""call {coordinator:x}
mov 0x30(%rsp),%r12
mov 0x38(%rsp),%r15
cmp $0xffffffffffffffff,%r12
je {base+0x528:x}
mov 0x50(%rsp),%rax
mov %rax,0x158(%rsp)
movups 0x40(%rsp),%xmm0
movups %xmm0,0x148(%rsp)
movzbl 0x58(%rsp),%eax
mov %r12,0x138(%rsp)
mov %r15,0x140(%rsp)
xor %ecx,%ecx
data16 cs nopw 0x0(%rax,%rax,1)""")
    pc = base+0x430
    for offset in range(0x54c,0x550):
        pc = block(request,pc,f"movb $0x0,{offset:#x}(%rsp,%rcx,1)")
    block(request,pc,f"""add $0x4,%rcx
cmp $0x41c,%rcx
jne {base+0x430:x}
movzbl %al,%esi
lea 0x138(%rsp),%rdi
lea 0x10(%rsp),%rdx
call {min(producer):x}""")
    from check_timed_poll import dominates
    dominates(request,base+0x46d,(base+0x3ee,base+0x3f4))
    if details:
        return {"producer_direct_through_call": prefix, ("direct_frame_write" if direct else "file_write_all"): costs}
    return prefix


def check_joined_sender(image):
    from check_bpe_tables_native import indirect_target
    from check_timed_poll import dominates
    scope = routine(image, "6scoped5scopeNCINvNt", "17client_checkpoint3run")
    b = min(scope)
    latch = min(routine(image, "10Dispatcher5latch"))
    join = int(scope[b+0x586][1].split()[1],16)
    assert "9JoinInner" in image.names[join] and "4join" in image.names[join]
    block(scope,b+0x40f,f"movzbl 0x13(%rsp),%eax\ncmp %bl,%al\njbe {b+0x431:x}")
    block(scope,b+0x431,f"movzbl %al,%esi\nmov 0xa0(%rsp),%rdi\ncall {latch:x}\ntest %rax,%rax\nje {b+0x55f:x}")
    for site, target in ((0x586,0x5de),(0x629,0x6e6)):
        block(scope,b+site,f"call {join:x}\nmov 0x28(%rsp),%rbx\nmov 0x30(%rsp),%r14\ntest %rbx,%rbx\nje {b+target:x}")
    block(scope,b+0x5de,f"test %r14,%r14\nje {b+0x5fc:x}")
    block(scope,b+0x6e6,f"test %r14,%r14\nje {b+0x778:x}")
    drop = int(scope[b+0x7a7][1].split()[1],16)
    assert "9drop_glue" in image.names[drop] and "8Response" in image.names[drop]
    assert "close" in image.names[indirect_target(image,scope[b+0x7b0])]
    block(scope,b+0x778,f"""movaps 0x50(%rsp),%xmm0
movaps 0x60(%rsp),%xmm1
movaps 0x70(%rsp),%xmm2
movaps %xmm2,0xd0(%rsp)
movaps %xmm1,0xc0(%rsp)
movaps %xmm0,0xb0(%rsp)
lea 0xb0(%rsp),%rdi
call {drop:x}
mov 0x14(%rsp),%edi""")
    block(scope,b+0x7b6,"xor %r14d,%r14d")
    # The shared success value is reachable only after ticket validation,
    # latching, and the successful outer and inner results of both joins.
    noreturn = (b+0x559,b+0x5d8)
    for pc, suffix in zip(noreturn,("18handle_alloc_error","9panic_fmt")):
        assert image.names[indirect_target(image,scope[pc])].endswith(suffix)
    for src,dst in ((0x416,0x431),(0x444,0x55f),(0x598,0x5de),(0x5e1,0x5fc),
                    (0x63b,0x6e6),(0x6e9,0x778)):
        dominates(scope,b+0x7b6,(b+src,b+dst),noreturn)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--joined-sender", action="store_true")
    parser.add_argument("--direct-frame-write", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.binary, joined=args.joined_sender, direct=args.direct_frame_write, details=True), indent=2))
