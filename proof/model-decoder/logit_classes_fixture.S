/* Run the original inlined public output boundary over a full vocabulary.
   Fabricate the decoder's saved caller frame for its authentic epilogue. */
.text
.global _start
_start:
    sub sp, sp, #150, lsl #12
    add x20, sp, #16
    adr x1, .Lwords
    mov x2, #0x5180
    movk x2, #2, lsl #16
    mov x3, x20
.Lcopy:
    ldp w4, w5, [x1], #8
    stp w4, w5, [x3], #8
    subs x2, x2, #2
    b.ne .Lcopy
    mov x4, #0x9173
    stur x4, [x20, #-8]
    str x4, [x3]
    sub sp, sp, #96
    adr x4, .Lreturned
    stp x29, x4, [sp]
    stp x28, x27, [sp, #16]
    stp x26, x25, [sp, #32]
    stp x24, x23, [sp, #48]
    stp x22, x21, [sp, #64]
    stp x20, x19, [sp, #80]
    sub sp, sp, #2, lsl #12
    sub sp, sp, #288
    b model_step + 0x1720
.Lreturned:
    cmp x0, #255
    b.ne .Lfail
    sub x1, x20, #8
    mov x2, #0x4610
    movk x2, #9, lsl #16
.Lwrite:
    mov x0, #1
    mov x8, #64
    svc #0
    cmp x0, #0
    b.le .Lfail
    add x1, x1, x0
    subs x2, x2, x0
    b.ne .Lwrite
    mov x0, #0
    b .Lexit
.Lfail:
    mov x0, #1
.Lexit:
    mov x8, #93
    svc #0
.balign 16
.Lwords:
    .incbin "logit-fixture"
