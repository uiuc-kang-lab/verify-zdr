//! The trusted launcher excludes the core's siblings from every private task.
use std::{env, io, mem};

pub(super) fn target() -> io::Result<usize> {
    let cpu: usize = env::var("V3_NOTIFICATION_CPU").ok()
        .and_then(|s| s.parse().ok())
        .filter(|&n| n < libc::CPU_SETSIZE as usize)
        .ok_or_else(|| io::Error::other("missing public notification CPU"))?;
    let inherited = mask()?;
    if unsafe { libc::CPU_ISSET(cpu, &inherited) } {
        return Err(io::Error::other("private task can run on notification CPU"));
    }
    Ok(cpu)
}

fn mask() -> io::Result<libc::cpu_set_t> {
    let mut set = unsafe { mem::zeroed() };
    if unsafe { libc::sched_getaffinity(0, mem::size_of_val(&set), &mut set) } != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(set)
}

pub(super) fn bind(cpu: usize) -> io::Result<()> {
    let mut set = unsafe { mem::zeroed() };
    unsafe { libc::CPU_SET(cpu, &mut set); }
    if unsafe { libc::sched_setaffinity(0, mem::size_of_val(&set), &set) } != 0 {
        return Err(io::Error::last_os_error());
    }
    let allowed = mask()?;
    if unsafe { libc::CPU_COUNT(&allowed) != 1 || !libc::CPU_ISSET(cpu, &allowed) } {
        return Err(io::Error::other("notification thread affinity differs"));
    }
    Ok(())
}
