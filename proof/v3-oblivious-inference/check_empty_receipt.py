"""Check the split service cannot confirm after EOF in the receipt header."""
from check_cache import instructions
from check_client_receipt import transfer
from check_receipt_read import error_tags
from check_separate_deadlines import SERVICE
from check_wipe import block
from compare_response_decoder import Image


def check(path, z3):
    image = Image(path, SERVICE)

    def code(pc, kind="t"):
        return instructions(path, image.names[pc], kind)

    block(code(0x1b990), 0x1c64f, """mov 0x28(%rsp),%r15
mov %r15,%rdi
mov %r14,%rsi
mov %rbx,%rdx
mov %rbx,%rcx
call 1ac10
mov $0x1,%r13b
cmp $0xff,%al
jne 1c6b2
mov %r15,%rdi
mov %r12,%rsi
mov 0x880(%rsp),%rdx
call 1a380
mov %eax,%r13d
or $0x2,%r13b""")
    confirm = code(0x1a380)
    block(confirm, 0x1a380, """push %r15
push %r14
push %rbx
sub $0x40,%rsp
mov %rdx,%rbx
mov %rsi,%r14
mov %rdi,%rsi
xorps %xmm0,%xmm0
movaps %xmm0,0x10(%rsp)
movaps %xmm0,(%rsp)
lea 0x20(%rsp),%rdi
mov %rsp,%rdx
mov $0x20,%ecx
mov $0x20,%r8d
call 1a9e0
cmpb $0x1,0x20(%rsp)
je 1a3f4""")
    block(confirm, 0x1a3f4, """xor %eax,%eax
add $0x40,%rsp
pop %rbx
pop %r14
pop %r15
ret""")
    read = code(0x1a9e0)
    block(read, 0x1a9e0, """push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x18,%rsp
mov %r8,0x10(%rsp)
mov %rcx,%r13
mov %rdx,%r14
mov %rdi,%rbx
movl $0x0,0xc(%rsp)
mov (%rsi),%r15
xor %r12d,%r12d
lea 0x6adf(%rip),%rbp
jmp 1aa30""")
    transfer(read, z3, 4, 0x1aa30, 0x1aa43, 0x1aa20, 0x1aa63, 0x1aacf, "%r12",
             {"%r15":"stream","%rsp":"base"},
             "call 1a740\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%rbp", base_offset=12)
    block(read, 0x1aacf, """mov $0x3,%al
mov %al,0x1(%rbx)
mov $0x1,%al
mov %al,(%rbx)
mov %rbx,%rax
add $0x18,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")
    block(code(0x1a740), 0x1a745, """mov (%rdi),%rax
test %rax,%rax
je 1a761
cmp $0x2,%eax
jne 1a793
mov 0x10(%rdi),%rdi
pop %rbx
pop %r14
pop %r15
jmp *0x5b025f(%rip)""")
    if (image.slots[0x5ca9c0] != 0x1d090 or image.slots[0x5cad08] != 0x21e40 or
            image.names[image.slots[0x5ca5a0]] != "recv"):
        raise ValueError("different receipt socket or syscall")
    socket = code(0x1d090, "T")
    block(socket, 0x1d090, """sub $0x18,%rsp
mov %rdx,%rcx
mov %rsi,%rdx
mov (%rdi),%esi
lea 0x8(%rsp),%rdi
xor %r8d,%r8d
call *0x5adc5e(%rip)
cmpl $0x1,0x8(%rsp)
jne 1d0c8
mov 0xc(%rsp),%edi
call *0x5adbdd(%rip)
mov %rax,%rdx
mov $0x1,%eax
add $0x18,%rsp
ret
mov 0x10(%rsp),%rdx
xor %eax,%eax
add $0x18,%rsp
ret""")
    block(code(0x21e40, "T"), 0x21e40, """push %rbx
mov %rdi,%rbx
mov %esi,%edi
mov %rdx,%rsi
mov %rcx,%rdx
mov %r8d,%ecx
call *0x5a874b(%rip)
cmp $0xffffffffffffffff,%rax
je 21e68
mov %rax,0x8(%rbx)
xor %eax,%eax
mov %eax,(%rbx)
mov %rbx,%rax
pop %rbx
ret
call *0x5a8dfa(%rip)
mov (%rax),%edi
call *0x5a859a(%rip)
mov %eax,0x4(%rbx)
mov $0x1,%eax
mov %eax,(%rbx)
mov %rbx,%rax
pop %rbx
ret""")
    step = code(0x214f0, "T")
    block(step, 0x214f0, """mov %rsi,%rdx
cmp $0x1,%rdi
jne 21523
push %r15
push %r14
push %rbx
sub $0x10,%rsp
mov %edx,%r14d
and $0x3,%r14d
lea 0x4803bc(%rip),%rax
movslq (%rax,%r14,4),%rcx
add %rax,%rcx
jmp *%rcx""")
    block(step, 0x21523, "xor %eax,%eax\nret")
    error_tags(path, step, 0x21510+0x4803bc)
