# int fixed_pipe_reads(int fd, struct slot slots[4], int64_t deadline_ns,
#                      int count_before_wait). Linux x86-64 SysV, CLOCK_MONOTONIC.
.text
.global fixed_pipe_reads
.type fixed_pipe_reads,@function
fixed_pipe_reads:
    push %rbp
    push %rbx
    push %r12
    push %r13
    push %r14
    push %r15
    sub $32,%rsp
    mov %edi,%ebx
    mov %rsi,%r12
    mov %rdx,%r13
    mov %ecx,%r14d
    xor %r15d,%r15d
    lea demands(%rip),%rbp
    mov %edi,(%rsp)
    movw $1,4(%rsp)                  # POLLIN
.macro clock_at offset,base
    mov $228,%eax                     # clock_gettime
    mov $1,%edi
    lea \offset(\base),%rsi
    syscall
    test %rax,%rax
    js .Ldone
.endm
.Lslot:
    test %r14d,%r14d
    jz .Lselect
    clock_at 1024,%r12
.Lioctl:
    mov $16,%eax                      # ioctl(fd, FIONREAD, &queued)
    mov %ebx,%edi
    mov $0x541b,%esi
    lea 1096(%r12),%rdx
    syscall
    cmp $-4,%rax
    je .Lint_ioctl
    test %rax,%rax
    js .Ldone
.Lselect:
    clock_at 1040,%r12
.Lpoll:
    clock_at 8,%rsp
    imul $1000000000,8(%rsp),%rax
    add 16(%rsp),%rax
    mov %r13,%rcx
    sub %rax,%rcx
    mov $0,%eax
    cmovs %rax,%rcx
    # Round the public remaining timeout up to milliseconds, as poll does.
    lea 999999(%rcx),%rax
    xor %edx,%edx
    mov $1000000,%ecx
    div %rcx
    mov %eax,%edx
    mov $7,%eax
    mov %rsp,%rdi
    mov $1,%esi
    syscall
    cmp $-4,%rax
    je .Lint_poll
    test %rax,%rax
    js .Ldone
    jz .Ltimeout
    movzwl 6(%rsp),%eax
    mov %ax,1100(%r12)
    test %ax,%ax
    jz .Linvalid
    test $0xffee,%ax                  # only POLLIN | POLLHUP
    jnz .Linvalid
    clock_at 1056,%r12
.Lread:
    xor %eax,%eax                     # read(fd, slot.data, demands[i])
    mov %ebx,%edi
    mov %r12,%rsi
    mov 0(%rbp,%r15,4),%edx
    syscall
    cmp $-4,%rax
    je .Lint_read
    mov %rax,1088(%r12)
    test %rax,%rax
    js .Ldone
    clock_at 1072,%r12
    inc %r15d
    add $1120,%r12
    cmp $4,%r15d
    jne .Lslot
    xor %eax,%eax
.Ldone:
    add $32,%rsp
    pop %r15
    pop %r14
    pop %r13
    pop %r12
    pop %rbx
    pop %rbp
    ret
.Lint_read:
    incl 1108(%r12)
    jmp .Lread
.Lint_poll:
    incl 1104(%r12)
    jmp .Lpoll
.Lint_ioctl:
    incl 1112(%r12)
    jmp .Lioctl
.Ltimeout:
    mov $-110,%eax                    # ETIMEDOUT
    jmp .Ldone
.Linvalid:
    mov $-71,%eax                     # EPROTO
    jmp .Ldone
.size fixed_pipe_reads,.-fixed_pipe_reads
.section .rodata
.align 4
demands:
    .long 1,3,1024,1024
.section .note.GNU-stack,"",@progbits
