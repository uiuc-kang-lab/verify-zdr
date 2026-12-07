// Appended only in the direct framed x86-64 Linux client.
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
compile_error!("the direct frame writer requires Linux x86-64");

core::arch::global_asm!(r#"
    .section .text.v3_write_private_frame,"ax",@progbits
    .p2align 4
    .globl v3_write_private_frame
    .hidden v3_write_private_frame
    .type v3_write_private_frame,@function
v3_write_private_frame:
    mov edx, 17
2:
    mov eax, 1
    syscall
    cmp rax, rdx
    je 3f
    cmp rax, -4
    je 2b
    test rax, rax
    jle 4f
    sub rdx, rax
    jb 5f
    add rsi, rax
    jmp 2b
3:
    mov eax, 17
4:
    ret
5:
    mov eax, 18
    ret
    .size v3_write_private_frame,.-v3_write_private_frame
    .previous
"#);

unsafe extern "C" {
    fn v3_write_private_frame(fd: i32, frame: *const u8) -> i64;
}

pub(super) trait FrameSink {
    fn write_fixed(&mut self, frame: &[u8; 17]) -> std::io::Result<()>;
}

impl FrameSink for std::fs::File {
    fn write_fixed(&mut self, frame: &[u8; 17]) -> std::io::Result<()> {
        use std::io::{Error, ErrorKind};
        use std::os::fd::AsRawFd;
        // The borrowed fd and all 17 bytes stay live through the last return.
        // The loop advances its pointer only after a bounded positive write.
        match unsafe { v3_write_private_frame(self.as_raw_fd(), frame.as_ptr()) } {
            17 => Ok(()),
            0 => Err(ErrorKind::WriteZero.into()),
            errno if errno < 0 => Err(Error::from_raw_os_error(-errno as i32)),
            _ => Err(ErrorKind::InvalidData.into()),
        }
    }
}

#[cfg(test)]
impl FrameSink for Vec<u8> {
    fn write_fixed(&mut self, frame: &[u8; 17]) -> std::io::Result<()> {
        self.extend_from_slice(frame);
        Ok(())
    }
}
