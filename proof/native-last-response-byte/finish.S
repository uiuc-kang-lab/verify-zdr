// Fixed public inputs, 256 records of 32 key bytes and 32 wire bytes.
// Every call owns fresh zeroed provider boxes and its own Awaiting state.
.text
.global _start
_start:
    ldr x0, [sp]
    add x9, sp, #8
    ldr x1, [x9]
    add x0, x9, x0, lsl #3
    add x0, x0, #8
    ldr x16, =0x55fa1c
    blr x16
    sub sp, sp, #768
    mov x26, sp
    mov x27, #0
next_record:
    mov x24, #64
    mov x25, x26
read_record:
    mov x0, #0
    mov x1, x25
    mov x2, x24
    mov x8, #63
    svc #0
    tbnz x0, #63, bad
    cbz x0, end_input
    add x25, x25, x0
    subs x24, x24, x0
    b.ne read_record
    add x19, x26, #128             // Awaiting starts here
    mov x20, #0
clear_owner:
    str xzr, [x19,x20]
    add x20, x20, #8
    cmp x20, #320
    b.lo clear_owner
    ldp q0,q1,[x26]
    add x9,x19,#40
    stp q0,q1,[x9]                // initiator Split receive key T2
    mov w9,#61440
    str w9,[x19,#0x134]
    add x21,x19,#0x88            // Primitives owned by the channel
    adr x10, unused_entropy
    mov x9,#1
    stp x9,x10,[x21]             // zero-sized fixture RNG
    mov x0,#1
    mov x1,#64
    bl boxed
    ldr x9,=0x5f0c20
    stp x0,x9,[x21,#16]
    mov x0,#1
    mov x1,#112
    bl boxed
    ldr x9,=0x5f0ca0
    stp x0,x9,[x21,#32]
    mov x0,#1
    mov x1,#32
    bl boxed
    ldr x9,=0x5f0d50
    stp x0,x9,[x21,#48]
    mov x0,x19
    add x1,x26,#32
    mov x2,#32
    add x3,x26,#512              // disjoint destination, never inspected by this fixture
    mov x4,#16
    bl awaiting_finish
    add x27,x27,#1
    b next_record
boxed:
    ldr x16,=0x560994             // linked musl calloc
    br x16
end_input:
    cmp x24,#64
    b.ne bad
    cmp x27,#256
    b.ne bad
    mov x0,#0
    b exit_guest
bad:
    mov x0,#1
exit_guest:
    mov x8,#93
    svc #0
.balign 8
unused_entropy:
    .quad 0,0,1,bad
