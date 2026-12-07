"""Audit the genuine sender's Linux x86-64 private 17-byte write loop."""
from check_bpe_tables_native import indirect_target
from check_wipe import block


def check_loop(code):
    start = min(code)
    loop, success, done, invalid = (start+n for n in (5, 0x26, 0x2b, 0x2c))
    end = block(code, start, f"""mov $0x11,%edx
mov $0x1,%eax
syscall
cmp %rdx,%rax
je {success:x}
cmp $0xfffffffffffffffc,%rax
je {loop:x}
test %rax,%rax
jle {done:x}
sub %rax,%rdx
jb {invalid:x}
add %rax,%rsi
jmp {loop:x}
mov $0x11,%eax
ret
mov $0x12,%eax
ret""")
    if end != code[max(code)][0]:
        raise ValueError("unexpected code after direct frame writer")

    def span(a, b):
        return sum(a <= pc < b for pc in code)

    return dict(through_first_syscall=span(start, start+0xc),
                complete=span(start,start+0x11) + span(success,invalid),
                extra_eintr=span(loop,start+0x17), extra_short=span(loop,success))


def check_call(image, producer, pc, writer):
    start = min(producer)
    call = block(producer, pc, "mov (%rbx),%edi\nlea 0x17(%rsp),%rsi")
    if indirect_target(image,producer[call]) != min(writer):
        raise ValueError("private frame no longer targets its direct writer")
    after = producer[call][0]
    # Both local error kinds, negative OS errno and success rejoin the
    # existing 33-byte stack wipe. Only OS errno can consult the Rust table.
    block(producer,after,f"""test %rax,%rax
je {start+0x68:x}
cmp $0x11,%rax
jne {start+0x74:x}
xor %eax,%eax
jmp {start+0xae:x}
movabs $0x1700000003,%rax
jmp {start+0xae:x}
test %rax,%rax
js {start+0x85:x}
movabs $0x1500000003,%rax
jmp {start+0xae:x}
mov 0x42f94c(%rip),%rcx
mov (%rcx),%rcx
lea 0x3bdcb2(%rip),%rdx
cmp %rdx,%rcx
jne {start+0x15d:x}
shl $0x20,%rax
mov %rax,%rcx
mov $0x2,%eax
sub %rcx,%rax""")
    install = block(producer, start+0x15d, "lea 0x3bdbe4(%rip),%rdi\nmov %rax,%rbx")
    target = indirect_target(image, producer[install])
    if not image.names.get(target,"").endswith("13set_functions19set_functions_inner"):
        raise ValueError("different terminal OS error conversion")
    block(producer,producer[install][0],f"mov %rbx,%rax\njmp {start+0x9f:x}")
    return after, start+0xae


def negative_controls(code):
    start = min(code)
    for offset, replacement in ((0, "mov $0x10,%edx"), (5, "mov $0x2,%eax"),
                                (0x15, f"je {start:x}"), (0x21, "sub %rax,%rsi")):
        changed = code.copy()
        changed[start+offset] = changed[start+offset][0], replacement
        try:
            check_loop(changed)
        except ValueError as error:
            if str(error) != "different instruction: " + replacement:
                raise
        else:
            raise ValueError("direct frame write mutation accepted")
