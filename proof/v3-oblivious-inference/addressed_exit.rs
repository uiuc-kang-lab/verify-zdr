//! Linux x86-64 addressed output sidecar. The caller supplies one fixed record on stdin.
use confined_inference::v3_wire;
use std::{arch::asm, io::{self, Read}};

const REFUSED: i32 = 65;
const IO_FAILURE: i32 = 74;

#[inline(never)]
fn write_and_exit(bytes: &[u8], status: i32) -> ! {
    let mut pointer = bytes.as_ptr();
    let mut remaining = bytes.len();
    let exit_code = loop {
        let written: isize;
        // Linux write(1, pointer, remaining). Rust guarantees the slice is live.
        unsafe {
            asm!("syscall", inlateout("rax") 1isize => written, in("rdi") 1usize,
                 in("rsi") pointer, in("rdx") remaining, lateout("rcx") _, lateout("r11") _,
                 options(nostack));
        }
        if written as usize == remaining {
            break status;
        }
        if written == -4 { // EINTR before any bytes were transferred
            continue;
        }
        if written <= 0 || written as usize > remaining {
            break IO_FAILURE;
        }
        pointer = pointer.wrapping_add(written as usize);
        remaining -= written as usize;
    };
    exit(exit_code)
}

#[inline(always)]
fn exit(code: i32) -> ! {
    unsafe { asm!("syscall", in("rax") 231usize, in("rdi") code as usize, options(noreturn, nostack)) }
}

fn main() {
    let mut record = [0; v3_wire::RESPONSE_BYTES];
    if io::stdin().lock().read_exact(&mut record).is_err() {
        exit(IO_FAILURE);
    }
    let mut bytes = [0; v3_wire::DELIVERY_CAPACITY];
    let reply = v3_wire::decode_for_delivery(&record, &mut [0; 2], &mut bytes);
    let status = i32::from(reply.disposition != v3_wire::ReplyDisposition::Answer) * REFUSED;
    // The decoder contract guarantees refusal has zero length.
    write_and_exit(&bytes[..reply.len], status)
}
