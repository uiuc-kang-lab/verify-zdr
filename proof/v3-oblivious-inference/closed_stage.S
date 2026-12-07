// x86-64 Linux SysV. State is 1,025 data bytes, a separate EOF byte,
// six padding bytes, then the 64-bit private width at offset 1,032.
.text
.global stage_read
.type stage_read,@function
stage_read:
    mov %rsi, %r8
    mov $1025, %edx
.Lread:
    xor %eax, %eax
    syscall
    cmp $-4, %rax
    je .Lread
    test %rax, %rax
    js .Lread_fail
    mov %rax, 1032(%r8)
    lea 1025(%r8), %rsi
    mov $1, %edx
.Lprobe:
    xor %eax, %eax
    syscall
    cmp $-4, %rax
    je .Lprobe
    test %rax, %rax
    jne .Lread_fail
    cmpq $1024, 1032(%r8)
    ja .Lread_fail
    xor %eax, %eax
    ret
.Lread_fail:
    mov $-1, %eax
    ret
.size stage_read,.-stage_read

.global stage_forbidden
.type stage_forbidden,@function
stage_forbidden:
    xor %eax, %eax
    cmpq $0, 1032(%rdi)
    setne %al
    xor $1, %esi
    and %esi, %eax
    ret
.size stage_forbidden,.-stage_forbidden

.global stage_write
.type stage_write,@function
stage_write:
    mov 1032(%rsi), %rdx
.Lwrite:
    mov $1, %eax
    syscall
    cmp $-4, %rax
    je .Lwrite
    cmp %rdx, %rax
    setne %al
    movzbl %al, %eax
    ret
.size stage_write,.-stage_write
.section .note.GNU-stack,"",@progbits
