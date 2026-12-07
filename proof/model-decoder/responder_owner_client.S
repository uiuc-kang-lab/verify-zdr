// Insert the unchanged selected-client vector's provider + initiate setup before this
// continuation. x26 addresses the fixture heap above the live effects::connect frame.
    add x0, sp, #0xb80
    mov x1, x19
    add x2, x26, #2688
    bl client_initiate
    add x9, sp, #0x7e0
    ldp q0, q1, [x26, #96]
    ldr q2, [x26, #128]
    stp q0, q1, [x9]
    str q2, [x9, #32]
    b client_second_flight
