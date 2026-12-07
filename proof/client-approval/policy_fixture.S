// Standalone calls to the selected policy routine using explicit verified-claim
// inputs. The program exits successfully only after all 192 changed bytes fail.
.text
.global _start
_start:
    sub sp, sp, #544
    mov x9, sp
    add x10, sp, #544
zero:
    stp xzr, xzr, [x9], #16
    cmp x9, x10
    b.ne zero
    ldr x9, =0x201a20
    mov x10, #21
    stp x9, x10, [sp]
    stp x9, x10, [sp, #48]
    mov x10, #32
    add x9, sp, #448
    stp x9, x10, [sp, #16]
    add x9, sp, #480
    stp x9, x10, [sp, #64]
    add x9, sp, #128
    str x9, [sp, #32]
    add x9, sp, #384
    str x9, [sp, #80]
    mov w9, #1
    strb w9, [sp, #88]
    bl decide
    cmn w0, #1
    b.ne failed
    mov x19, #0
cases:
    cmp x19, #128
    b.hs report
    add x20, sp, #256
    add x20, x20, x19
    mov w21, #9
    b run_case
report:
    cmp x19, #160
    b.hs measurement
    add x20, sp, #256
    add x20, x20, x19
    mov w21, #10
    b run_case
measurement:
    add x20, sp, #320
    add x20, x20, x19
    mov w21, #5
run_case:
    mov w9, #1
    strb w9, [x20]
    bl decide
    strb wzr, [x20]
    cmp w0, w21
    b.ne failed
    add x19, x19, #1
    cmp x19, #192
    b.ne cases
    mov x0, #0
    b exit
failed:
    mov x0, #1
exit:
    mov x8, #93
    svc #0
decide:
    mov x0, sp
    add x1, sp, #256
    add x2, sp, #48
    add x3, sp, #416
    b policy_gate
