//! Normalize the initial Linux worker stack mapping before locking it.
use std::{fs, hint::black_box, io};

const STACK_BYTES: usize = 512 * 1024;
const PAGE_BYTES: usize = 4096;

fn stack_mapping() -> io::Result<(usize, usize)> {
    let maps = fs::read_to_string("/proc/self/maps")?;
    let mut stacks = maps.lines().filter(|row| row.split_ascii_whitespace().last() == Some("[stack]"));
    let range = stacks.next().and_then(|row| row.split_ascii_whitespace().next())
        .and_then(|range| range.split_once('-'));
    let bounds = range.and_then(|(lo, hi)| {
        Some((usize::from_str_radix(lo, 16).ok()?, usize::from_str_radix(hi, 16).ok()?))
    });
    bounds.filter(|_| stacks.next().is_none()).ok_or_else(|| io::Error::other("ambiguous worker stack"))
}

// Keep every frame live across the recursive call. The mapping check below
// also handles a compiler or kernel with different stack-growth behavior.
#[inline(never)]
fn touch_down_to(last_page: usize, frames_left: usize) {
    let mut page_part = [0u8; 512];
    if black_box(page_part.as_ptr().addr()) > last_page + PAGE_BYTES - 1 && frames_left > 0 {
        touch_down_to(last_page, frames_left - 1);
    }
    black_box(&mut page_part);
}

#[repr(C)]
struct Limit {
    soft: std::ffi::c_ulong,
    hard: std::ffi::c_ulong,
}

fn cap_stack() -> io::Result<()> {
    // x86_64 Linux musl ABI, for this single-process worker only.
    unsafe extern "C" {
        fn getrlimit(resource: i32, limit: *mut Limit) -> i32;
        fn setrlimit(resource: i32, limit: *const Limit) -> i32;
    }
    const RLIMIT_STACK: i32 = 3;
    let mut current = Limit { soft: 0, hard: 0 };
    if unsafe { getrlimit(RLIMIT_STACK, &mut current) } != 0 {
        return Err(io::Error::last_os_error());
    }
    let size = STACK_BYTES as std::ffi::c_ulong;
    if current.soft < size || current.hard < size {
        return Err(io::Error::other("worker stack limit below reservation"));
    }
    let limit = Limit { soft: size, hard: size };
    if unsafe { setrlimit(RLIMIT_STACK, &limit) } != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

pub fn prepare() -> io::Result<()> {
    let (lo, hi) = stack_mapping()?;
    let base = hi.checked_sub(STACK_BYTES).ok_or_else(|| io::Error::other("invalid stack end"))?;
    let marker = 0u8;
    let current = (&marker as *const u8).addr();
    if base > lo || !(lo..hi).contains(&current) {
        return Err(io::Error::other("worker stack outside public reservation"));
    }
    cap_stack()?;
    touch_down_to(base, STACK_BYTES / 256);
    if stack_mapping()? != (base, hi) {
        return Err(io::Error::other("worker stack did not reach the public reservation"));
    }
    Ok(())
}
