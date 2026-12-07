//! Public challenge on the inherited bidirectional prepared-caller socket.
use std::io;

#[inline(never)]
pub fn confirm() -> io::Result<()> {
    let mut packet = [0u8; 33];
    let received = unsafe {
        libc::recv(0, packet.as_mut_ptr().cast(), packet.len(), libc::MSG_TRUNC)
    };
    if received != packet.len() as isize || packet[0] != b'Q' {
        return Err(io::Error::other("invalid caller readiness challenge"));
    }
    packet[0] = b'Y';
    let sent = unsafe {
        libc::send(0, packet.as_ptr().cast(), packet.len(), libc::MSG_NOSIGNAL)
    };
    if sent != packet.len() as isize {
        return Err(io::Error::other("caller readiness failed"));
    }
    Ok(())
}
