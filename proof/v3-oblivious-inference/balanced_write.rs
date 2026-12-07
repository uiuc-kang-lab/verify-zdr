// Alternate x86-64 writer for the count-balanced gated recipient.
#[inline(never)]
fn write_and_exit(bytes: &[u8], status: i32) -> ! {
    // The initial slice is live throughout this non-returning block. Only a
    // positive short write advances its pointer and reduces its length.
    unsafe {
        asm!(
            "2:",
            "mov eax, 1",
            "mov edi, 1",
            "syscall",
            "cmp rax, -4",
            "je 2b",
            "mov edi, 74",
            "cmp rax, rdx",
            "cmove edi, r8d",
            "setb cl",
            "test rax, rax",
            "setg r11b",
            "test cl, r11b",
            "jnz 3f",
            "mov eax, 231",
            "syscall",
            "ud2",
            "3:",
            "add rsi, rax",
            "sub rdx, rax",
            "jmp 2b",
            in("rsi") bytes.as_ptr(),
            in("rdx") bytes.len(),
            in("r8") status,
            options(noreturn, nostack),
        )
    }
}
