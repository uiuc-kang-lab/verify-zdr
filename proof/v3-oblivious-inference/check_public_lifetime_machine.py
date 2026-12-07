"""Check the enrolled x86 supervisor's startup, fork outcomes and retirement calls offline."""
import argparse
import json
from pathlib import Path
import re
import tempfile

from canonical_candidate_profile import PUBLIC_LIFETIME, SPECIALIZED_WORKER, check_supervised_service
from check_cache import instructions
from check_sqrt import output
from check_wipe import block
from compare_stack_wipe import relocations, symbols

def audit(image):
    slots = relocations(image)
    names = {line.split(maxsplit=2)[2]: int(line.split()[0], 16)
             for line in output("nm", "-nC", image).splitlines()
             if len(line.split(maxsplit=2)) == 3 and line.split()[1] in ("t", "T", "W")}
    execute, = [n for n in symbols(image).values() if "9lifecycle7executeNtCs" in n
                and "_13nitro_service13LinuxPlatformE" in n]
    code = instructions(image, execute, "t")
    parent = min(code)
    sleep = instructions(image, "3std6thread9functions5sleep", "T")
    timer = min(sleep)

    pointer_ops = {}

    def bind(body, pc, target):
        end, asm = body[pc]
        operand = re.search(r"(-?0x[0-9a-f]+)\(%rip\)", asm)
        if not operand:
            raise ValueError(f"missing linked operand at {pc:x}")
        address = end + int(operand[1], 16)
        op = asm.split()[0]
        # A relaxed LEA uses the function address itself, while MOV reads
        # that address from a relocated slot. Check the emitted form at
        # each pointer setup. Ordinary indirect calls always use a slot.
        if target in ("std::thread::functions::park", "clock_nanosleep"):
            if op not in ("lea", "mov"):
                raise ValueError(f"different function pointer setup at {pc:x}")
            pointer_ops[pc] = op
        if (address if op == "lea" else slots.get(address)) != names[target]:
            raise ValueError(f"different linked target at {pc:x}: expected {target}")
        body[pc] = end, asm.replace(operand[0], target)

    drop = "<confined_nitro::nsm::Nsm as core::ops::drop::Drop>::drop"
    platform = "<nitro_service::LinuxPlatform as confined_boundary::lifecycle::Platform>::"
    for offset, name in ((0x1a, "<confined_nitro::nsm::Nsm>::open"), (0x2e, drop),
                         (0x58, "getpid"), (0x61, "fork"), (0x81, drop),
                         (0x92, "std::thread::functions::sleep"), (0x9f, "kill"),
                         (0xaa, "reboot"), (0xb0, "std::thread::functions::park"),
                         (0xd7, "prctl"), (0xe5, "getppid"), (0x10b, "reboot"),
                         (0x111, "std::thread::functions::park")):
        bind(code, parent+offset, name)
    bind(sleep, timer+0x31, "clock_nanosleep")
    bind(sleep, timer+0xb0, "core::panicking::assert_failed::<i32, i32>")
    block(code, parent, f"""push %rbp
push %r15
push %r14
push %r12
push %rbx
sub $0x10,%rsp
mov %rdi,%r14
call {names[platform+"harden"]:x}
mov $0x1,%bl
test %al,%al
je {parent+0x49:x}
call *<confined_nitro::nsm::Nsm>::open
mov %rax,%r15
cmpb $0x2,0x8(%r14)
je {parent+0x34:x}
lea 0x4(%r14),%rdi
call *{drop}
mov %r15,%r12
shr $0x20,%r12
mov %r15d,0x4(%r14)
mov %r12b,0x8(%r14)
cmp $0x2,%r12b
jne {parent+0x58:x}
mov %ebx,%eax
add $0x10,%rsp
pop %rbx
pop %r12
pop %r14
pop %r15
pop %rbp
ret
call *getpid
mov %eax,(%r14)""")
    block(code, parent+0x61, f"""call *fork
test %eax,%eax
je {parent+0xc4:x}
mov %eax,%ebp
mov %r15d,0x8(%rsp)
mov %r12b,0xc(%rsp)
movb $0x2,0x8(%r14)
lea 0x8(%rsp),%rdi
call *<confined_nitro::nsm::Nsm as core::ops::drop::Drop>::drop
test %ebp,%ebp
jle {parent+0x106:x}
mov $0x12c,%edi
xor %esi,%esi
call *std::thread::functions::sleep
mov %ebp,%edi
mov $0x9,%esi
call *kill
mov $0x4321fedc,%edi
call *reboot
{pointer_ops[parent+0xb0]} std::thread::functions::park,%rbx
nopw 0x0(%rax,%rax,1)
call *%rbx
jmp {parent+0xc0:x}""")

    # fork()==0 enters the child. The ordinary return from session joins the
    # common epilogue. fork()<0 reaches the separate untimed poweroff block.
    end = block(code, parent+0xc4, f"""mov $0x1,%edi
mov $0x9,%esi
xor %edx,%edx
xor %ecx,%ecx
xor %r8d,%r8d
xor %eax,%eax
call *prctl
test %eax,%eax
jne {parent+0x49:x}
call *getppid
cmp (%r14),%eax
jne {parent+0x49:x}
mov %r14,%rdi
call {names[platform+"session"]:x}
mov %eax,%ebx
xor $0x1,%bl
jmp {parent+0x49:x}
mov $0x4321fedc,%edi
call *reboot
{pointer_ops[parent+0x111]} std::thread::functions::park,%rbx
nopl 0x0(%rax,%rax,1)
call *%rbx
jmp {parent+0x120:x}""")
    if end != code[max(code)][0]:
        raise ValueError("unclassified lifecycle instructions after failed-fork park")

    block(sleep, timer, f"""push %rbp
mov %rsp,%rbp
push %r15
push %r14
push %r12
push %rbx
sub $0x20,%rsp
test %rdi,%rdi
sete %al
test %esi,%esi
sete %cl
test %cl,%al
jne {timer+0x8d:x}
mov %rdi,%rbx
mov %esi,%eax
movabs $0x7fffffffffffffff,%r15
lea -0x38(%rbp),%r14
{pointer_ops[timer+0x31]} clock_nanosleep,%r12
jmp {timer+0x52:x}""")
    block(sleep, timer+0x40, f"""mov %eax,%eax
test %rbx,%rbx
setne %cl
test %rax,%rax
setg %dl
or %cl,%dl
je {timer+0x8d:x}
cmp %r15,%rbx
mov %r15,%rcx
cmovb %rbx,%rcx
mov %rcx,-0x38(%rbp)
mov %rax,-0x30(%rbp)
sub %rcx,%rbx
mov $0x1,%edi
xor %esi,%esi
mov %r14,%rdx
mov %r14,%rcx
call *%r12
mov %eax,-0x24(%rbp)
test %eax,%eax
je {timer+0x40:x}
cmp $0x4,%eax
jne {timer+0x9a:x}
add -0x38(%rbp),%rbx
mov -0x30(%rbp),%rax
jmp {timer+0x42:x}
add $0x20,%rsp
pop %rbx
pop %r12
pop %r14
pop %r15
pop %rbp
ret""")

    # The error edge prepares two static diagnostic pointers and enters the
    # verified panic target. Their contents are immaterial to reaching it.
    pc = timer+0x9a
    for reg in ("%rdx", "%r9"):
        pc, asm = sleep[pc]
        if not re.fullmatch(r"lea -?0x[0-9a-f]+\(%rip\)," + reg, asm):
            raise ValueError("different sleep error setup")
    block(sleep, pc, """lea -0x24(%rbp),%rsi
xor %edi,%edi
xor %ecx,%ecx
call *core::panicking::assert_failed::<i32, i32>""")

    # CLOCK_MONOTONIC (1) and relative flags (0) take the nonzero-clock
    # path. Follow the actual syscall trampoline and raw errno conversion.
    clock = names["clock_nanosleep"]
    block(instructions(image, " W clock_nanosleep", "W"), clock, f"""cmp $0x3,%edi
je {clock+0x61:x}
mov %edi,%eax
sub $0x8,%rsp
mov %rdx,%r10
mov %rcx,%r11
or %esi,%eax
je {clock+0x3d:x}
sub $0x8,%rsp
movslq %esi,%rdx
mov %rcx,%r8
movslq %edi,%rsi
push $0x0
mov %r10,%rcx
xor %r9d,%r9d
mov $0xe6,%edi
call {names["__syscall_cp"]:x}
pop %rdx
pop %rcx
neg %eax
add $0x8,%rsp
ret""")
    block(instructions(image, " t __syscall_cp", "t"), names["__syscall_cp"],
          f"jmp {names['__syscall_cp_c']:x}")
    block(instructions(image, " t __syscall_cp_c", "t"), names["__syscall_cp_c"], """mov %rdi,%rax
mov %r8,%r10
mov %rsi,%rdi
mov %r9,%r8
mov %rdx,%rsi
mov 0x8(%rsp),%r9
mov %rcx,%rdx
syscall
ret""")

    block(instructions(image, " T kill", "T"), names["kill"], """sub $0x8,%rsp
movslq %edi,%rdi
movslq %esi,%rsi
mov $0x3e,%eax
syscall""")
    block(instructions(image, " T reboot", "T"), names["reboot"], """sub $0x8,%rsp
movslq %edi,%rdx
mov $0xa9,%eax
mov $0xfee1dead,%edi
mov $0x28121969,%esi
syscall""")
    return parent, timer, clock


def retirement(image):
    data = image.read_bytes()
    parent, timer, clock = audit(image)
    section, = [row.split() for row in output("objdump", "-h", image).splitlines()
                if row.split()[1:2] == [".text"]]
    mutations = (
        (parent+0x8b, "bf 2c 01 00 00", "bf 2b 01 00 00", "mov $0x12b,%edi"),
        (parent+0x9a, "be 09 00 00 00", "be 00 00 00 00", "mov $0x0,%esi"),
        (timer+0x7e, "83 f8 04", "83 f8 05", "cmp $0x5,%eax"),
        (clock+0x2a, "bf e6 00 00 00", "bf 23 00 00 00", "mov $0x23,%edi"),
        (parent+0x89, "7e 7b", "7f 7b", f"jg {parent+0x106:x}"),
        (parent+0x101, "e9 43 ff ff ff", "e9 00 00 00 00", f"jmp {parent+0x106:x}"),
    )
    with tempfile.TemporaryDirectory() as tmp:
        changed = Path(tmp)/"service"
        for pc, original, replacement, instruction in mutations:
            offset = int(section[5], 16) + pc - int(section[3], 16)
            expected = bytes.fromhex(original)
            if data[offset:offset+len(expected)] != expected:
                raise ValueError(f"unexpected instruction encoding at {pc:x}")
            changed.write_bytes(data[:offset] + bytes.fromhex(replacement) + data[offset+len(expected):])
            try:
                audit(changed)
            except ValueError as error:
                if str(error) != f"different instruction: {instruction}":
                    raise
            else:
                raise ValueError(f"accepted mutated instruction at {pc:x}")
    return dict(lifetime_seconds=300, clock="CLOCK_MONOTONIC",
                signal=9, reboot_command="LINUX_REBOOT_CMD_POWER_OFF",
                rejected_mutations=["299-second timer", "signal zero", "wrong retry errno",
                                    "wrong sleep syscall", "successful parent skips sleep", "returning worker requests poweroff"])


def check(image, profile=PUBLIC_LIFETIME):
    if profile not in (PUBLIC_LIFETIME, SPECIALIZED_WORKER):
        raise ValueError("this profile has no enrolled 300-second lifecycle")
    pin = check_supervised_service(image, profile)
    if profile == PUBLIC_LIFETIME:
        sleep = instructions(image, "3std6thread9functions5sleep", "T")
        block(sleep, 0x5a285a, "lea -0x592c85(%rip),%rdx\nlea 0x37a78(%rip),%r9")
    return dict(service=pin, **retirement(image))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service", type=Path)
    parser.add_argument("--candidate-profile", choices=(PUBLIC_LIFETIME, SPECIALIZED_WORKER), default=PUBLIC_LIFETIME)
    args = parser.parse_args()
    print(json.dumps(check(args.service, args.candidate_profile), indent=2))
