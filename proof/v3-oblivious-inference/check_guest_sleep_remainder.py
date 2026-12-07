"""Check timer wakeup and interrupted-sleep remainder paths in the enrolled x86 guest bzImage."""
import argparse
import gzip
import hashlib
import struct
import tempfile
from pathlib import Path

from canonical_candidate_profile import SPECIALIZED_WORKER, supervised_evidence
from check_packet_clock_kernel import instructions

ELF_SHA256 = "4cf3908bce27ae331654f949f47132586a342ac475807d0ef79e3ca3ec5d22a2"


def text_symbol(elf, index, name):
    # Offsets of the compressed kallsyms tables in this stripped, pinned ELF.
    markers, names, tokens, indices = 0x11be120, 0x10c13d8, 0x11be630, 0x11be990
    cursor = names + struct.unpack_from("<I", elf, markers + 4*(index//256))[0]
    for _ in range(index % 256 + 1):
        size = elf[cursor]
        cursor += 1
        if size >= 128:
            size = (size & 127) + 128*elf[cursor]
            cursor += 1
        compressed = elf[cursor:cursor+size]
        cursor += size
    parts = []
    for token in compressed:
        pos = tokens + struct.unpack_from("<H", elf, indices + 2*token)[0]
        parts.append(elf[pos:elf.index(0, pos)])
    symbol = b"".join(parts)
    offset = struct.unpack_from("<i", elf, 0x11beb90 + 4*index)[0]
    base, = struct.unpack_from("<Q", elf, 0x120f628)
    if symbol[:1] not in (b"T", b"t") or symbol[1:].decode() != name or offset >= 0:
        raise ValueError(f"different guest kernel symbol at index {index}")
    return base - 1 - offset


def check_syscall(elf, block, nanosleep, ret, indirect, sleep, init, wake):
    dispatch = text_symbol(elf, 34, "x64_sys_call")
    handler = text_symbol(elf, 12001, "__x64_sys_clock_nanosleep")
    common = text_symbol(elf, 11915, "common_nsleep_timens")
    get = text_symbol(elf, 11357, "get_timespec64")
    copy_from = text_symbol(elf, 42863, "_copy_from_user")
    no_restart = text_symbol(elf, 6043, "do_no_restart_syscall")

    entry = text_symbol(elf, 77845, "do_syscall_64")
    enter = text_symbol(elf, 77987, "syscall_enter_from_user_mode")
    leave = text_symbol(elf, 77993, "syscall_exit_to_user_mode")
    select_signal = text_symbol(elf, 6151, "get_signal")
    signal_path = text_symbol(elf, 1996, "arch_do_signal_or_restart")
    deliver = text_symbol(elf, 1990, "handle_signal")
    restart_syscall = text_symbol(elf, 6041, "__x64_sys_restart_syscall")
    restart = text_symbol(elf, 78369, "hrtimer_nanosleep_restart")

    # Linked addresses in the first ELF PT_LOAD segment. Clock ID 1 indexes
    # the monotonic operations object, whose +0x30 slot is the sleep handler.
    def word(address):
        return struct.unpack_from("<Q", elf, 0x200000 + address - 0xffffffff81000000)[0]

    ops = word(0xffffffff81e15ae0 + 8)
    if ops != 0xffffffff81e159e0 or word(ops + 0x30) != common:
        raise ValueError("different monotonic sleep operation")
    # For a native syscall number accepted by entry filtering, save the return value in pt_regs.
    block(entry+0xe, entry+0x45, f"""movslq %esi,%rsi
mov %rbx,%rdi
call {enter:#x}
cmp $0x1c5,%eax
ja {entry+0x72:#x}
movslq %eax,%rdx
cmp $0x1c6,%rdx
sbb %rdx,%rdx
mov %eax,%esi
mov %rbx,%rdi
and %edx,%esi
call {dispatch:#x}
mov %rax,0x50(%rbx)
mov %rbx,%rdi
call {leave:#x}""")
    # Retain the restart-block code for relative sleeps and install its deadline.
    block(nanosleep+0xa3, nanosleep+0xce, f"""cmp $0xfffffdfc,%eax
je {nanosleep+0xce:#x}
cltq
mov -0x30(%rbp),%rdx
sub %gs:0x28,%rdx
jne {nanosleep+0x112:#x}
add $0x50,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
jmp {ret:#x}""")
    block(nanosleep+0xce, nanosleep+0x112, f"""mov $0xfffffffffffffdfe,%rax
test %r12d,%r12d
je {nanosleep+0xac:#x}
mov -0x48(%rbp),%rax
mov 0xc(%rax),%eax
movq ${restart:#x},0x440(%r14)
mov %eax,0x448(%r14)
mov -0x60(%rbp),%rax
mov %rax,0x458(%r14)
mov 0x10(%r14),%eax
mov %rax,0x438(%r14)
mov $0xfffffffffffffdfc,%rax
jmp {nanosleep+0xac:#x}""")
    # The native restart entry reuses the saved clock and absolute hard deadline.
    block(restart_syscall, restart_syscall+0x2a, f"""endbr64
push %rbp
mov %gs:0x23940,%rax
lea 0x438(%rax),%rdi
mov 0x440(%rax),%rax
mov %rsp,%rbp
call {indirect:#x}
pop %rbp
jmp {ret:#x}""")
    block(restart, restart+0x89, f"""endbr64
push %rbp
mov $0x9,%ecx
xor %edx,%edx
mov %rsp,%rbp
push %r12
mov %rdi,%r12
push %rbx
lea -0x60(%rbp),%rbx
mov %rbx,%rdi
sub $0x50,%rsp
mov 0x10(%r12),%esi
mov %gs:0x28,%rax
mov %rax,-0x18(%rbp)
xor %eax,%eax
rep stos %rax,%es:(%rdi)
mov %rbx,%rdi
call {init:#x}
xor %esi,%esi
mov %rbx,%rdi
movq ${wake:#x},-0x38(%rbp)
mov %gs:0x23940,%rax
mov %rax,-0x20(%rbp)
mov 0x20(%r12),%rax
mov %rax,-0x48(%rbp)
mov %rax,-0x40(%rbp)
call {sleep:#x}
mov -0x18(%rbp),%rdx
sub %gs:0x28,%rdx
jne {restart+0x89:#x}
add $0x50,%rsp
cltq
pop %rbx
pop %r12
pop %rbp
jmp {ret:#x}""")
    # A selected signal takes the delivery branch. Without one, native restart rewinds RIP.
    block(signal_path+0x30, signal_path+0x65, f"""mov %r12,%rdi
call {select_signal:#x}
test %al,%al
jne {signal_path+0xaa:#x}
mov 0x78(%rbx),%rdx
cmp $0xffffffff,%edx
je {signal_path+0x65:#x}
mov 0x50(%rbx),%rax
mov %gs:0x23940,%rcx
movslq %eax,%rsi
testb $0x6,0x10(%rcx)
cmovne %rsi,%rax
cmp $0xfffffffffffff000,%rax
ja {signal_path+0xb7:#x}""")
    block(signal_path+0xaa, signal_path+0xbf, f"""mov %rbx,%rsi
mov %r12,%rdi
call {deliver:#x}
jmp {signal_path+0x8e:#x}
cmp $0xfffffffffffffdfc,%rax
je {signal_path+0xdb:#x}""")
    block(signal_path+0xdb, signal_path+0x102, f"""mov 0x438(%rcx),%rax
and $0x2,%eax
cmp $0x1,%rax
sbb %rax,%rax
subq $0x2,0x80(%rbx)
and $0xdb,%eax
mov %rax,0x50(%rbx)
jmp {signal_path+0x65:#x}""")
    # On signal delivery the restart-block result becomes -EINTR in saved RAX.
    block(deliver+0x10, deliver+0x41, f"""mov 0x78(%rsi),%rdx
mov %rsi,%rbx
mov %gs:0x23940,%r13
cmp $0xffffffff,%edx
je {deliver+0x41:#x}
mov 0x50(%rsi),%rax
testb $0x6,0x10(%r13)
movslq %eax,%rcx
cmovne %rcx,%rax
cmp $0xfffffffffffff000,%rax
ja {deliver+0x121:#x}""")
    block(deliver+0x121, deliver+0x14e, f"""cmp $0xfffffffffffffdff,%rax
je {deliver+0x15a:#x}
cmp $0xfffffffffffffe00,%rax
jge {deliver+0x14e:#x}
and $0xfffffffffffffffd,%rax
cmp $0xfffffffffffffdfc,%rax
jne {deliver+0x41:#x}
movq $0xfffffffffffffffc,0x50(%rbx)
jmp {deliver+0x41:#x}""")

    # For syscall 230 these comparisons lead to the native sleep handler.
    block(dispatch, dispatch+0x16, f"""endbr64
push %rbp
mov %rsp,%rbp
cmp $0xb3,%esi
je {dispatch+0x1566:#x}
ja {dispatch+0x84:#x}""")
    block(dispatch+0x84, dispatch+0xb6, f"""cmp $0x116,%esi
je {dispatch+0x1550:#x}
ja {dispatch+0x103:#x}
cmp $0xe9,%esi
je {dispatch+0x155b:#x}
ja {dispatch+0x226:#x}
cmp $0xd0,%esi
je {dispatch+0x1453:#x}
ja {dispatch+0x34f:#x}""")
    block(dispatch+0x34f, dispatch+0x373, f"""cmp $0xde,%esi
je {dispatch+0x1a8e:#x}
jbe {dispatch+0x65c:#x}
cmp $0xe4,%esi
je {dispatch+0x1aa4:#x}
ja {dispatch+0xc9f:#x}""")
    block(dispatch+0xc9f, dispatch+0xcce, f"""cmp $0xe7,%esi
je {dispatch+0x1831:#x}
cmp $0xe8,%esi
je {dispatch+0x1826:#x}
cmp $0xe5,%esi
je {dispatch+0x181b:#x}
call {handler:#x}
pop %rbp
jmp {ret:#x}""")
    # Native pt_regs arguments, clock lookup, request validation and relative copyout pointer.
    block(handler+0x13, handler+0xe8, f"""mov 0x38(%rdi),%rbx
mov 0x68(%rdi),%r12
mov %gs:0x28,%rax
mov %rax,-0x28(%rbp)
xor %eax,%eax
mov 0x70(%rdi),%rax
mov 0x60(%rdi),%rsi
mov %eax,%r13d
test %eax,%eax
js {handler+0x10f:#x}
cmp $0xb,%eax
ja {handler+0xe8:#x}
movslq %eax,%rdx
cmp $0xc,%rdx
sbb %rdx,%rdx
and %edx,%eax
cltq
mov -0x7e1ea520(,%rax,8),%r14
movq $0x0,-0x38(%rbp)
movq $0x0,-0x30(%rbp)
test %r14,%r14
je {handler+0xe8:#x}
cmpq $0x0,0x30(%r14)
je {handler+0x13b:#x}
lea -0x38(%rbp),%rdi
call {get:#x}
test %eax,%eax
jne {handler+0x132:#x}
cmpq $0x0,-0x38(%rbp)
js {handler+0xe8:#x}
cmpq $0x3b9ac9ff,-0x30(%rbp)
ja {handler+0xe8:#x}
mov %r12d,%esi
and $0x1,%r12d
jne {handler+0x12c:#x}
xor %edx,%edx
test %rbx,%rbx
setne %dl
mov %gs:0x23940,%rax
mov %r13d,%edi
mov %edx,0x44c(%rax)
lea -0x38(%rbp),%rdx
movq ${no_restart:#x},0x440(%rax)
mov %rbx,0x450(%rax)
mov 0x30(%r14),%rax
call {indirect:#x}
cltq
jmp {handler+0xef:#x}""")
    block(handler+0xef, handler+0x10f, f"""mov -0x28(%rbp),%rdx
sub %gs:0x28,%rdx
jne {handler+0x144:#x}
add $0x18,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %rbp
jmp {ret:#x}""")
    # Native input copies two words. The compat narrowing preserves every valid nanosecond field.
    block(get, get+0x65, f"""endbr64
push %rbp
mov $0x10,%edx
mov %rsp,%rbp
push %rbx
mov %rdi,%rbx
lea -0x20(%rbp),%rdi
sub $0x18,%rsp
mov %gs:0x28,%rax
mov %rax,-0x10(%rbp)
xor %eax,%eax
movq $0x0,-0x20(%rbp)
movq $0x0,-0x18(%rbp)
call {copy_from:#x}
test %eax,%eax
jne {get+0x80:#x}
mov %eax,%edx
mov -0x20(%rbp),%rax
mov %gs:0x23940,%rsi
mov %rax,(%rbx)
mov -0x18(%rbp),%rax
testb $0x2,0x10(%rsi)
mov %eax,%ecx
cmovne %rcx,%rax
mov %rax,0x8(%rbx)""")
    # Relative flags bypass absolute time-namespace translation and select relative timer mode 1.
    block(common, common+0x56, f"""endbr64
movabs $0x225c17d03,%rax
push %rbp
mov %rsp,%rbp
push %r12
mov %edi,%r12d
movabs $0x7fffffffffffffff,%rdi
push %rbx
mov (%rdx),%rcx
mov 0x8(%rdx),%rdx
cmp %rax,%rcx
jg {common+0x39:#x}
imul $0x3b9aca00,%rcx,%rcx
lea (%rcx,%rdx,1),%rdi
mov %esi,%ebx
and $0x1,%ebx
jne {common+0x56:#x}
xor $0x1,%ebx
mov %r12d,%edx
mov %ebx,%esi
call {nanosleep:#x}
pop %rbx
pop %r12
pop %rbp
jmp {ret:#x}""")


def check_rearm(elf, block, sleep, start, unlock, ret):
    wrapper = text_symbol(elf, 11553, "hrtimer_start_range_ns")
    schedule = text_symbol(elf, 78167, "schedule")
    active = text_symbol(elf, 11511, "hrtimer_active")
    cancel = text_symbol(elf, 11543, "hrtimer_try_to_cancel.part.0")
    lock = text_symbol(elf, 78381, "_raw_spin_lock_irqsave")
    remove = text_symbol(elf, 11541, "__remove_hrtimer")

    # Each loop iteration passes soft and hard-minus-soft for the same sleeper.
    block(sleep, sleep+0xac, f"""push %rbp
mov %esi,%ecx
mov %rsp,%rbp
push %r13
mov $0x2001,%r13d
push %r12
push %rbx
mov %rdi,%rbx
mov %gs:0x23940,%r12
sub $0x18,%rsp
mov %gs:0x28,%rax
mov %rax,0x10(%rsp)
xor %eax,%eax
mov %r13d,%eax
xchg %eax,0x18(%r12)
mov 0x20(%rbx),%rsi
mov 0x18(%rbx),%rdx
mov %rbx,%rdi
sub %rsi,%rdx
call {wrapper:#x}
cmpq $0x0,0x40(%rbx)
je {sleep+0x58:#x}
call {schedule:#x}
mov %rbx,%rdi
call {active:#x}
test %al,%al
je {sleep+0x7e:#x}
mov %rbx,%rdi
call {cancel:#x}
test %eax,%eax
jns {sleep+0x7e:#x}
pause
mov %rbx,%rdi
call {active:#x}
test %al,%al
jne {sleep+0x64:#x}
cmpq $0x0,0x40(%rbx)
je {sleep+0x9a:#x}
mov (%r12),%rax
test $0x20000,%eax
jne {sleep+0x9a:#x}
mov (%r12),%rax
xor %ecx,%ecx
test $0x4,%al
je {sleep+0x31:#x}
mov %gs:0x23940,%r12
movl $0x0,0x18(%r12)""")

    # Observing an inactive timer requires a stable base and even sequence.
    block(active, active+0x45, f"""endbr64
mov 0x30(%rdi),%rdx
mov 0x10(%rdx),%eax
test $0x1,%al
je {active+0x18:#x}
pause
mov 0x10(%rdx),%eax
test $0x1,%al
jne {active+0xf:#x}
cmpb $0x0,0x38(%rdi)
jne {active+0x3b:#x}
cmp %rdi,0x18(%rdx)
je {active+0x3b:#x}
mov 0x10(%rdx),%ecx
cmp %eax,%ecx
jne {active+0x4:#x}
mov 0x30(%rdi),%rax
cmp %rax,%rdx
jne {active+0x4:#x}
xor %eax,%eax
jmp {ret:#x}
mov $0x1,%eax
jmp {ret:#x}""")
    # Cancellation returns -1 if this timer is the base's running callback.
    block(cancel, cancel+0x99, f"""push %rbp
mov %rsp,%rbp
push %r13
push %r12
push %rbx
mov %rdi,%rbx
mov 0x30(%rbx),%r12
cmp $0xffffffff82950500,%r12
je {cancel+0x68:#x}
mov (%r12),%rdi
call {lock:#x}
mov 0x30(%rbx),%rsi
mov %rax,%r13
cmp %rsi,%r12
jne {cancel+0x5c:#x}
mov $0xffffffff,%r12d
cmp 0x18(%rsi),%rbx
je {cancel+0x43:#x}
xor %r12d,%r12d
testb $0x1,0x38(%rbx)
jne {cancel+0x6c:#x}
mov (%rsi),%rdi
mov %r13,%rsi
call {unlock:#x}
mov %r12d,%eax
pop %rbx
pop %r12
pop %r13
pop %rbp
jmp {ret:#x}
mov (%r12),%rdi
mov %rax,%rsi
call {unlock:#x}
pause
jmp {cancel+0xc:#x}
xor %ecx,%ecx
mov $0x1f1c0,%rax
mov %rbx,%rdi
mov $0x1,%r12d
add %gs:0x7eee89d2(%rip),%rax # 0x151c8
cmp %rax,(%rsi)
sete %cl
xor %edx,%edx
call {remove:#x}
mov 0x30(%rbx),%rsi
jmp {cancel+0x43:#x}""")

    # The wrapper locks the observed timer base and checks it again before use.
    block(wrapper, wrapper+0x78, f"""endbr64
cmpq $0x0,0x28(%rdi)
je {wrapper+0xc2:#x}
push %rbp
mov %ecx,%eax
shr $0x2,%eax
xor $0x1,%eax
mov %rsp,%rbp
push %r15
and $0x1,%eax
push %r14
push %r13
mov %rdx,%r13
push %r12
mov %rsi,%r12
push %rbx
mov %rdi,%rbx
sub $0x8,%rsp
cmpb $0x0,0x3a(%rdi)
sete %dl
cmp %dl,%al
jne {wrapper+0xc9:#x}
mov 0x30(%rbx),%r14
cmp $0xffffffff82950500,%r14
je {wrapper+0xbe:#x}
mov (%r14),%rdi
mov %ecx,-0x2c(%rbp)
call {lock:#x}
cmp 0x30(%rbx),%r14
mov -0x2c(%rbp),%ecx
mov %rax,%r15
jne {wrapper+0xad:#x}
mov %r14,%r8
mov %r13,%rdx
mov %r12,%rsi
mov %rbx,%rdi
call {start:#x}""")

    # If the base changed, unlock and retry lookup.
    block(wrapper+0xad, wrapper+0xc2, f"""mov (%r14),%rdi
mov %rax,%rsi
mov %ecx,-0x2c(%rbp)
call {unlock:#x}
mov -0x2c(%rbp),%ecx
pause
jmp {wrapper+0x43:#x}""")

    # The range setter preserves the mode, timer, base, soft expiry and slack arguments.
    block(start, start+0x72, f"""push %rbp
mov %ecx,%r9d
mov %rsp,%rbp
push %r15
mov $0x1f1c0,%r15
push %r14
mov %r15,%rax
mov %r8,%r14
push %r13
mov %rdx,%r13
push %r12
mov %rsi,%r12
push %rbx
mov %rdi,%rbx
sub $0x20,%rsp
mov (%r8),%rcx
add %gs:0x7eee8803(%rip),%rax # 0x151c8
cmp %rdi,0x28(%rcx)
sete %sil
cmp %rax,%rcx
sete %dl
and %edx,%esi
movzbl 0x38(%rdi),%edx
mov %sil,-0x41(%rbp)
test $0x1,%dl
je {start+0x72:#x}
cmp %rax,%rcx
mov %esi,%eax
mov %r8,%rsi
mov %r9d,-0x30(%rbp)
sete %cl
xor $0x1,%eax
and %eax,%ecx
movzbl %cl,%ecx
call {remove:#x}
mov -0x30(%rbp),%r9d""")


def audit(exe, elf):
    init = text_symbol(elf, 11519, "__hrtimer_init")
    start = text_symbol(elf, 11551, "__hrtimer_start_range_ns")
    sleep = text_symbol(elf, 78367, "do_nanosleep.constprop.0")
    convert = text_symbol(elf, 11353, "ns_to_timespec64")
    copyout = text_symbol(elf, 11573, "nanosleep_copyout")
    put = text_symbol(elf, 11355, "put_timespec64")
    copy = text_symbol(elf, 42861, "_copy_to_user")
    indirect = text_symbol(elf, 78461, "__x86_indirect_thunk_rax")
    ret = text_symbol(elf, 78520, "__x86_return_thunk")

    queue = text_symbol(elf, 11533, "__hrtimer_run_queues")
    wake = text_symbol(elf, 11525, "hrtimer_wakeup")
    relock = text_symbol(elf, 78431, "_raw_spin_lock_irq")
    task_wake = text_symbol(elf, 8003, "wake_up_process")
    nanosleep = text_symbol(elf, 11575, "hrtimer_nanosleep")
    dequeue = text_symbol(elf, 77411, "timerqueue_del")
    unlock = text_symbol(elf, 78385, "_raw_spin_unlock_irqrestore")
    softirq = text_symbol(elf, 11535, "hrtimer_run_softirq")
    interrupt = text_symbol(elf, 11569, "hrtimer_interrupt")
    tick = text_symbol(elf, 11571, "hrtimer_run_queues")
    clock = text_symbol(elf, 11683, "ktime_get_update_offsets_now")
    invoke = text_symbol(elf, 78474, "__x86_indirect_thunk_r13")

    def block(addr, end, expected):
        if instructions(exe, addr, end) != expected.splitlines():
            raise ValueError(f"different guest sleep instructions at {addr:#x}")

    check_syscall(elf, block, nanosleep, ret, indirect, sleep, init, wake)

    check_rearm(elf, block, sleep, start, unlock, ret)

    # Stack sleeper starts at rbp-0x78. Its callback is at +0x28 and task at +0x40.
    block(nanosleep, nanosleep+0x6c, f"""endbr64
push %rbp
mov $0x9,%ecx
mov %rsp,%rbp
push %r15
push %r14
lea -0x78(%rbp),%r15
push %r13
push %r12
mov %esi,%r12d
mov %edx,%esi
push %rbx
mov %rdi,%rbx
mov %r15,%rdi
mov %r12d,%edx
mov %gs:0x23940,%r14
sub $0x50,%rsp
mov %gs:0x28,%rax
mov %rax,-0x30(%rbp)
xor %eax,%eax
cmpl $0x64,0x6c(%r14)
rep stos %rax,%es:(%rdi)
cmovge 0xa70(%r14),%rax
mov %r15,%rdi
mov %rax,%r13
call {init:#x}
xor %edx,%edx
test %rbx,%rbx
lea (%rbx,%r13,1),%rax
mov %rbx,-0x58(%rbp)""")
    block(nanosleep+0x6c, nanosleep+0xa3, f"""cmovs %rdx,%rbx
mov %r12d,%esi
movabs $0x7fffffffffffffff,%rdx
mov %r15,%rdi
movq ${wake:#x},-0x50(%rbp)
cmp %r13,%rbx
mov %r14,-0x38(%rbp)
cmovl %r13,%rbx
cmp %rbx,%rax
cmovl %rdx,%rax
mov %rax,-0x60(%rbp)
call {sleep:#x}""")
    # Clock acquisition and argument handoff in the three queue callers.
    block(softirq+0x4a, softirq+0x8c, f"""call {clock:#x}
mov $0xf0,%ecx
mov %r12,%rdx
mov %rbx,%rdi
mov %rax,%rsi
mov 0xb8(%rbx),%rax
mov %rax,0x1b8(%rbx)
mov 0xf8(%rbx),%rax
mov %rax,0x1f8(%rbx)
mov 0x138(%rbx),%rax
mov %rax,0x238(%rbx)
call {queue:#x}""")
    block(interrupt+0x7f, interrupt+0x8b, f"""call {clock:#x}
mov %rax,-0x50(%rbp)
mov %rax,%r14""")
    block(interrupt+0xe2, interrupt+0xf5, f"""mov %r14,%rsi
mov $0xf,%ecx
mov %rbx,%rdx
mov %r15,%rdi
call {queue:#x}""")
    block(tick+0x6f, tick+0x77, f"""call {clock:#x}
mov %rax,%r13""")
    block(tick+0xc3, tick+0xd6, f"""mov %r12,%rdx
mov %r13,%rsi
mov %rbx,%rdi
mov $0xf,%ecx
call {queue:#x}""")
    # Relative mode 1 and clock ID 1 select index 0 in the per-CPU bases.
    if struct.unpack_from("<i", elf, 0x200000 + 0xe15500 + 4)[0] != 0:
        raise ValueError("different monotonic hrtimer base index")
    block(init, init+0xc6, f"""push %rbp
xor %eax,%eax
mov %rsp,%rbp
push %r15
mov $0x1f1c0,%r15
push %r14
push %r13
mov %edx,%r13d
push %r12
mov %rdi,%r12
add $0x8,%rdi
push %rbx
mov %r12,%rcx
mov %edx,%ebx
movq $0x0,-0x8(%rdi)
shr $0x2,%ebx
movq $0x0,0x30(%rdi)
and $0xfffffffffffffff8,%rdi
mov %ebx,%r14d
and $0x1,%ebx
sub %rdi,%rcx
and $0x1,%r14d
shl $0x2,%ebx
add $0x40,%ecx
shr $0x3,%ecx
rep stos %rax,%es:(%rdi)
add %gs:0x7eee925b(%rip),%r15 # 0x151c8
test %esi,%esi
jne {init+0xae:#x}
mov %edx,%eax
and $0x1,%eax
cmp $0x1,%eax
adc $0x0,%ebx
shr $0x3,%r13d
movzwl 0xfbc611(%rip),%edx # 0xffffffff820e8598
movslq %ebx,%rbx
mov %r12,(%r12)
mov %r13d,%eax
add $0x1,%rbx
mov %r14b,%dl
shl $0x6,%rbx
and $0x1,%eax
add %rbx,%r15
mov %al,%dh
mov %dx,0x3a(%r12)
mov %r15,0x30(%r12)
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
jmp {ret:#x}
cmp $0xf,%esi
jg {init+0xc6:#x}
movslq %esi,%rax
mov -0x7e1eab00(,%rax,4),%eax
cmp $0x8,%eax
je {init+0xc6:#x}
add %eax,%ebx
jmp {init+0x6c:#x}""")
    # Queue time is the supplied sample plus the selected base offset.
    block(queue+0x11, queue+0x15, """mov %rsi,-0x48(%rbp)""")
    block(queue+0x48, queue+0x67, f"""mov 0x28(%rdx),%r14
mov -0x48(%rbp),%r12
add 0x38(%rdx),%r12
test %r14,%r14
je {queue+0x155:#x}
lea 0x20(%rdx),%rax
mov %rax,-0x38(%rbp)
jmp {queue+0x90:#x}""")
    block(queue+0x90, queue+0xf3, f"""cmp 0x20(%r14),%r12
jl {queue+0x155:#x}
addl $0x1,0x10(%r15)
mov %r14,0x18(%r15)
addl $0x1,0x10(%r15)
movzbl 0x38(%r14),%eax
mov (%r15),%r13
movb $0x0,0x38(%r14)
test $0x1,%al
je {queue+0xda:#x}
mov -0x38(%rbp),%rdi
mov %r14,%rsi
call {dequeue:#x}
test %al,%al
jne {queue+0xda:#x}
mov 0x8(%r15),%ecx
mov $0x1,%eax
shl %cl,%eax
not %eax
and %eax,0x8(%r13)
mov -0x30(%rbp),%rsi
mov %rbx,%rdi
mov 0x28(%r14),%r13
call {unlock:#x}
mov %r14,%rdi
cs call {invoke:#x}""")
    # A callback returning zero is cleared under the reacquired base lock.
    block(queue+0xf3, queue+0x107, f"""mov %rbx,%rdi
mov %eax,%r13d
call {relock:#x}
test %r13d,%r13d
je {queue+0x67:#x}""")
    block(queue+0x67, queue+0x90, f"""addl $0x1,0x10(%r15)
addl $0x1,0x10(%r15)
cmp %r14,0x18(%r15)
jne {queue+0x14e:#x}
mov 0x28(%r15),%r14
movq $0x0,0x18(%r15)
test %r14,%r14
je {queue+0x155:#x}""")

    # The callback clears the task marker before waking the saved task.
    block(wake, wake+0x30, f"""endbr64
mov 0x40(%rdi),%rax
movq $0x0,0x40(%rdi)
test %rax,%rax
je {wake+0x29:#x}
push %rbp
mov %rax,%rdi
mov %rsp,%rbp
call {task_wake:#x}
xor %eax,%eax
pop %rbp
jmp {ret:#x}
xor %eax,%eax
jmp {ret:#x}""")
    # The cleared marker and the nonpositive remainder both lead to a zero return.
    block(sleep+0xac, sleep+0xb3, f"""cmpq $0x0,0x40(%rbx)
je {sleep+0x12d:#x}""")
    block(sleep+0x12d, sleep+0x131, f"""xor %eax,%eax
jmp {sleep+0xeb:#x}""")
    block(sleep+0xeb, sleep+0x10a, f"""mov 0x10(%rsp),%rdx
sub %gs:0x28,%rdx
jne {sleep+0x138:#x}
add $0x18,%rsp
pop %rbx
pop %r12
pop %r13
pop %rbp
jmp {ret:#x}""")

    # Relative start: soft = saturating(clock + duration), then the hard
    # expiry at offset 0x18 adds the nonnegative timer slack with saturation.
    block(start+0x72, start+0xc2, f"""mov %r12,%rcx
test $0x1,%r9b
je {start+0x132:#x}
mov %r9d,-0x30(%rbp)
mov 0x30(%r14),%rax
call {indirect:#x}
xor %edx,%edx
test %r12,%r12
mov -0x30(%rbp),%r9d
cmovns %r12,%rdx
lea (%r12,%rax,1),%rcx
movabs $0x7fffffffffffffff,%r12
cmp %rax,%rdx
cmovl %rax,%rdx
mov %r12,%rax
cmp %rdx,%rcx
jge {start+0x12f:#x}
cmpb $0x0,-0x41(%rbp)
mov %r12,0x20(%rbx)
mov %rax,0x18(%rbx)""")
    block(start+0x12f, start+0x164, """mov %rcx,%r12
xor %edx,%edx
test %r13,%r13
lea 0x0(%r13,%rcx,1),%rax
mov %r12,0x20(%rbx)
cmovs %rdx,%r13
movabs $0x7fffffffffffffff,%rdx
cmp %r12,%r13
cmovl %r12,%r13
cmp %r13,%rax
cmovl %rdx,%rax
cmpb $0x0,-0x41(%rbp)
mov %rax,0x18(%rbx)""")
    block(sleep+0xbf, sleep+0xeb, f"""mov 0x30(%rbx),%rax
mov 0x18(%rbx),%r13
mov 0x30(%rax),%rax
call {indirect:#x}
sub %rax,%r13
xor %eax,%eax
movq $0x0,(%rsp)
movq $0x0,0x8(%rsp)
test %r13,%r13
jg {sleep+0x10a:#x}""")
    block(sleep+0x10a, sleep+0x12d, f"""mov %r13,%rdi
call {convert:#x}
lea 0x438(%r12),%rdi
mov %rsp,%rsi
mov %rdx,0x8(%rsp)
mov %rax,(%rsp)
call {copyout:#x}
jmp {sleep+0xeb:#x}""")
    block(convert, convert+0x39, f"""endbr64
mov %rdi,%rax
test %rdi,%rdi
jle {convert+0x39:#x}
shr $0x9,%rax
mov %rdi,%rcx
movabs $0x44b82fa09b5a53,%rdx
mul %rdx
mov %rdx,%rax
shr $0xb,%rax
imul $0x3b9aca00,%rax,%rsi
sub %rsi,%rcx
mov %rcx,%rdx
jmp {ret:#x}""")
    block(copyout, copyout+0x16, f"""endbr64
push %rbp
mov %rdi,%rax
mov %rsi,%rdi
mov 0x14(%rax),%edx
mov %rsp,%rbp
cmp $0x1,%edx
je {copyout+0x33:#x}""")
    block(copyout+0x33, copyout+0x40, f"""mov 0x18(%rax),%rsi
call {put:#x}
test %eax,%eax
je {copyout+0x28:#x}""")
    block(copyout+0x28, copyout+0x33, f"""mov $0xfffffdfc,%eax
pop %rbp
jmp {ret:#x}""")
    block(put, put+0x44, f"""endbr64
push %rbp
mov %rdi,%rax
mov %rsi,%rdi
mov %rsp,%rbp
sub $0x18,%rsp
mov %gs:0x28,%rdx
mov %rdx,-0x8(%rbp)
mov 0x8(%rax),%rdx
mov (%rax),%rax
lea -0x18(%rbp),%rsi
mov %rax,-0x18(%rbp)
mov %rdx,-0x10(%rbp)
mov $0x10,%edx
call {copy:#x}
neg %rax
sbb %eax,%eax
and $0xfffffff2,%eax""")


def enrolled_elf(image):
    data = image.read_bytes()
    record = supervised_evidence(SPECIALIZED_WORKER)["bootstrap"]["kernel"]
    if len(data) != record["bytes"] or hashlib.sha256(data).hexdigest() != record["sha256"]:
        raise ValueError("different enrolled guest bzImage")
    setup = ((data[0x1f1] or 4) + 1)*512
    offset, size = struct.unpack_from("<II", data, 0x248)
    elf = gzip.decompress(data[setup+offset:setup+offset+size])
    if hashlib.sha256(elf).hexdigest() != ELF_SHA256:
        raise ValueError("different guest kernel executable payload")
    return elf


def check(image):
    elf = enrolled_elf(image)
    from check_guest_vdso_clock import audit as audit_vdso, extract as extract_vdso
    audit_vdso(extract_vdso(elf))
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/"kernel"
        exe.write_bytes(elf)
        audit(exe, elf)
        # Verify that the clock operation table, as well as the instructions,
        # participates in the check even after bypassing the enrollment digest.
        slot = 0x200000 + 0xe159e0 + 0x30
        modified = elf[:slot] + bytes(8) + elf[slot+8:]
        try:
            audit(exe, modified)
        except ValueError as error:
            if str(error) != "different monotonic sleep operation":
                raise
        else:
            raise ValueError("accepted a missing monotonic sleep operation")
        # .text begins at file offset 0x200000 and virtual address 0xffffffff81000000.
        for address, original, changed, block_start in (
            (0xffffffff81a37f94, b"\x31\xc9", b"\xff\xc1", 0xffffffff81a37f00),
            (0xffffffff8102d685, b"\xfc", b"\xfb", 0xffffffff8102d661),
            (0xffffffff8112c364, b"\x0f\x8c", b"\x0f\x8f", 0xffffffff8112c360),
            (0xffffffff81a37fd0, b"\x49\x29\xc5", b"\x49\x01\xc5", 0xffffffff81a37fbf),
            (0xffffffff81128b23, b"\x48\xc1\xe8\x0b", b"\x48\xc1\xe8\x0a", 0xffffffff81128b00),
        ):
            pos = address - 0xffffffff81000000 + 0x200000
            if elf[pos:pos+len(original)] != original:
                raise ValueError("different mutation site")
            exe.write_bytes(elf[:pos] + changed + elf[pos+len(original):])
            try:
                audit(exe, elf)
            except ValueError as error:
                if str(error) != f"different guest sleep instructions at {block_start:#x}":
                    raise
            else:
                raise ValueError("accepted modified guest sleep path")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("bzimage", type=Path)
    check(cli.parse_args().bzimage)
    print("Checked the enrolled guest vDSO clock routes and native timer, wakeup, remainder and signal paths.")
