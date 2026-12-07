// The predecessor's startup invokes run_case with the selected musl TLS template.
run_case:
    sub sp, sp, #144
    mov w9, #-1
    str w9, [sp, #32]
    strb wzr, [sp, #36]
    stp xzr, xzr, [sp, #48]
    stp xzr, xzr, [sp, #64]
    add x0, sp, #32
    add x1, sp, #48
    add x8, sp, #80
    bl nsm_evidence
    mrs x10, tpidr_el0
    sub x10, x10, #0xa4
    ldr w9, [x10]
    str w9, [sp]
    ldrb w9, [sp, #36]
    strb w9, [sp, #4]
    ldr x9, [sp, #80]
    cmn x9, #1
    b.ne failure
    ldrb w9, [sp, #88]
    strb w9, [sp, #5]
    add x0, sp, #32
    add x1, sp, #48
    add x8, sp, #112
    bl nsm_evidence
    ldr x9, [sp, #112]
    cmn x9, #1
    b.ne failure
    ldrb w9, [sp, #120]
    strb w9, [sp, #6]
    mov x0, #1
    mov x1, sp
    mov x2, #7
    mov x8, #64
    svc #0
    cmp x0, #7
    b.ne failure
    mov x0, #0
    b done
failure:
    mov x0, #1
done:
    mov x8, #93
    svc #0
