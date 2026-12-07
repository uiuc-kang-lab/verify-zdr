# Linux x86-64 SysV. One public poll and one single-byte transfer per byte.
# int transfer(fd, data, count, writing, timeout_ms). Return zero on success.
.text
.global transfer
.type transfer,@function
transfer:
    push %rbx
    push %r12
    push %r13
    push %r14
    push %r15
    sub $8,%rsp
    mov %edi,(%rsp)
    mov %rsi,%r12
    mov %rdx,%r13
    mov %r8d,%r14d
    mov $45,%r15d                 # recvfrom
    mov $44,%eax                  # sendto
    test %ecx,%ecx
    cmovnz %eax,%r15d
    mov $1,%ebx                   # POLLIN
    mov $4,%eax                   # POLLOUT
    cmovnz %eax,%ebx
    mov %bx,4(%rsp)
    shr $2,%ebx
    shl $14,%ebx                     # 0 on recvfrom, MSG_NOSIGNAL on sendto
    test %r13,%r13
    jz .Lsuccess
.Lbyte:
    mov $7,%eax                   # poll
    mov %rsp,%rdi
    mov $1,%esi
    mov %r14d,%edx
    syscall
    cmp $1,%rax
    jne .Lpoll_failed
    mov %r15d,%eax
    mov (%rsp),%edi
    mov %r12,%rsi
    mov $1,%edx
    mov %ebx,%r10d
    xor %r8d,%r8d
    xor %r9d,%r9d
    syscall
    cmp $1,%rax
    jne .Lio_failed
    inc %r12
    dec %r13
    jnz .Lbyte
.Lsuccess:
    xor %eax,%eax
.Lreturn:
    add $8,%rsp
    pop %r15
    pop %r14
    pop %r13
    pop %r12
    pop %rbx
    ret
.Lpoll_failed:
    test %rax,%rax
    jne .Lreturn
    mov $-110,%eax                # ETIMEDOUT
    jmp .Lreturn
.Lio_failed:
    test %rax,%rax
    jne .Lreturn
    mov $-32,%eax                 # early EOF
    jmp .Lreturn
.size transfer,.-transfer
.section .note.GNU-stack,"",@progbits
