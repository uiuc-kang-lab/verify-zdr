"""Check the timed service's confirmation gate and its framed receipt cursor."""
from check_cache import instructions
from check_client_receipt import transfer
from check_receipt_read import error_tags
from check_timed_poll import SERVICE
from check_wipe import block
from compare_response_decoder import Image


def check(path,z3):
    image = Image(path,SERVICE)
    def body(pc,kind="t"):
        return instructions(path,image.names[pc],kind)

    # The successful writer passes its stream to confirm. In the open
    # state the read adapter delegates to the underlying vsock descriptor.
    handler = body(0x1b9c0)
    block(handler,0x1c67f,"""mov 0x28(%rsp),%r15
mov %r15,%rdi
mov %r14,%rsi
mov %rbx,%rdx
mov %rbx,%rcx
call 1ac40
mov $0x1,%r13b
cmp $0xff,%al
jne 1c6e2
mov %r15,%rdi
mov %r12,%rsi
mov 0x880(%rsp),%rdx
call 1a3b0
mov %eax,%r13d
or $0x2,%r13b
jmp 1c6e2""")
    adapter = body(0x1a770,"t")
    block(adapter,0x1a770,"""push %r15
push %r14
push %rbx
mov (%rdi),%rax
test %rax,%rax
je 1a791
cmp $0x2,%eax
jne 1a7c3
mov 0x10(%rdi),%rdi
pop %rbx
pop %r14
pop %r15
jmp *0x5b0b8f(%rip)""")
    socket = body(0x1d0c0,"T")
    block(socket,0x1d0c0,"""sub $0x18,%rsp
mov %rdx,%rcx
mov %rsi,%rdx
mov (%rdi),%esi
lea 0x8(%rsp),%rdi
xor %r8d,%r8d
call *0x5aebe6(%rip)
cmpl $0x1,0x8(%rsp)
jne 1d0f8
mov 0xc(%rsp),%edi
call *0x5ae53d(%rip)
mov %rax,%rdx
mov $0x1,%eax
add $0x18,%rsp
ret
mov 0x10(%rsp),%rdx
xor %eax,%eax
add $0x18,%rsp
ret""")
    recv = body(0x1d210,"T")
    block(recv,0x1d210,"""push %rbx
mov %rdi,%rbx
mov %esi,%edi
mov %rdx,%rsi
mov %rcx,%rdx
mov %r8d,%ecx
call *0x5ae393(%rip)
cmp $0xffffffffffffffff,%rax
je 1d238
mov %rax,0x8(%rbx)
xor %eax,%eax
mov %eax,(%rbx)
mov %rbx,%rax
pop %rbx
ret
call *0x5aea1a(%rip)
mov (%rax),%edi
call *0x5ae4d2(%rip)
mov %eax,0x4(%rbx)
mov $0x1,%eax
mov %eax,(%rbx)
mov %rbx,%rax
pop %rbx
ret""")
    step = body(0x21640,"T")
    block(step,0x21640,"""mov %rsi,%rdx
cmp $0x1,%rdi
jne 21673
push %r15
push %r14
push %rbx
sub $0x10,%rsp
mov %edx,%r14d
and $0x3,%r14d
lea 0x48136c(%rip),%rax
movslq (%rax,%r14,4),%rcx
add %rax,%rcx
jmp *%rcx""")
    block(step,0x21673,"xor %eax,%eax\nret")
    error_tags(path,step,0x4a29cc)
    if (image.slots[0x5cb320] != 0x1d0c0 or image.slots[0x5cbcc0] != 0x1d210 or
            image.names[image.slots[0x5cb5b8]] != "recv"):
        raise ValueError("different linked receipt reader")

    # Header and payload use distinct cursors. A zero return or a terminal
    # error bypasses success. Positive short reads consume exactly their count.
    read = body(0x1aa10)
    block(read,0x1aa10,"""push %rbp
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
lea 0x6bff(%rip),%rbp
jmp 1aa60""")
    block(read,0x1aa93,"""mov 0xc(%rsp),%ecx
mov %ecx,%r12d
bswap %r12d
mov $0x4,%al
cmp %r12,%r13
jb 1ab01
test %ecx,%ecx
je 1ab01
cmp %r12,0x10(%rsp)
jb 1ab01
xor %r13d,%r13d
jmp 1aacb""")
    block(read,0x1aaf7,"""mov %r12,0x8(%rbx)
xor %eax,%eax
jmp 1ab06
mov $0x3,%al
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
    calls = "call 1a770\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%rbp"
    transfer(read,z3,4,0x1aa60,0x1aa73,0x1aa50,0x1aa93,0x1aaff,"%r12",
             {"%r15":"stream","%rsp":"base"},calls,base_offset=12)
    for size in range(1,33):
        transfer(read,z3,size,0x1aacb,0x1aad8,0x1aac0,0x1aaf7,0x1aaff,"%r13",
                 {"%r12":"size","%r14":"base","%r15":"stream"},calls)

    # The ordinary true return needs 32 payload bytes equal to the digest
    # of the passed response body (four framing bytes skipped).
    confirm = body(0x1a3b0)
    block(confirm,0x1a3b0,"""push %r15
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
call 1aa10
cmpb $0x1,0x20(%rsp)
je 1a424
cmpq $0x20,0x28(%rsp)
jne 1a424
cmp $0x4,%rbx
jb 1a430
add $0xfffffffffffffffc,%rbx
add $0x4,%r14
lea 0x20(%rsp),%r15
mov %r15,%rdi
mov %r14,%rsi
mov %rbx,%rdx
call *0x5b1031(%rip)
mov %rsp,%rdi
mov %r15,%rsi
call 1a580
jmp 1a426
xor %eax,%eax
add $0x40,%rsp
pop %rbx
pop %r14
pop %r15
ret""")
    same = body(0x1a580)
    block(same,0x1a580,"""movdqu (%rdi),%xmm0
movdqu 0x10(%rdi),%xmm1
movdqu (%rsi),%xmm2
pcmpeqb %xmm0,%xmm2
movdqu 0x10(%rsi),%xmm0
pcmpeqb %xmm1,%xmm0
pand %xmm2,%xmm0
pmovmskb %xmm0,%eax
cmp $0xffff,%eax
sete %al
ret""")
    digest = image.names[image.slots[0x5cb448]]
    if "11ReceiptHash" not in digest or not digest.endswith("7effects4Hash6sha256"):
        raise ValueError("different receipt digest")
    return digest
