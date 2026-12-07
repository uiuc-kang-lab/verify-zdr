// SysV x86-64. Select one 65-byte public fixture and its 32-byte digest.
// void select_fixture(unsigned bit, const char *a, const char *b, char *out)
.text
.globl select_fixture
.type select_fixture,@function
select_fixture:
    neg %edi
    xor %r8d,%r8d
.Lbyte:
    movzbl (%rsi,%r8),%eax
    movzbl (%rdx,%r8),%r9d
    xor %eax,%r9d
    and %edi,%r9d
    xor %r9d,%eax
    mov %al,(%rcx,%r8)
    inc %r8d
    cmp $97,%r8d
    jne .Lbyte
    ret
.size select_fixture,.-select_fixture
.section .note.GNU-stack,"",@progbits
