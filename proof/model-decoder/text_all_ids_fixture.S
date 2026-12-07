/* Call the original full tokenizer decoder separately for every possible
   model output ID; write the raw Result record, both canaries and all bytes. */
.text
.global _start
_start:
    sub sp, sp, #448
    mov x19, #0
    ldr x20, =151936
    ldr x21, =0xa5a5a5a5a5a5a5a5
next_id:
    str w19, [sp]
    add x9, sp, #16
    mov x10, #26
1:  stp x21, x21, [x9], #16
    subs x10, x10, #1
    b.ne 1b
    mov x0, sp                     /* one input u32 */
    mov x1, #1
    add x2, sp, #40
    mov x3, #384
    mov x4, #1
    add x8, sp, #16
    bl token_decode
    add x9, sp, #16
    mov x10, #416
2:  mov x0, #1
    mov x1, x9
    mov x2, x10
    mov x8, #64
    svc #0
    cmp x0, #0
    b.le bad
    add x9, x9, x0
    subs x10, x10, x0
    b.ne 2b
    add x19, x19, #1
    cmp x19, x20
    b.lo next_id
    mov x0, #0
    b exit
bad:
    mov x0, #2
exit:
    mov x8, #93
    svc #0
.ltorg
