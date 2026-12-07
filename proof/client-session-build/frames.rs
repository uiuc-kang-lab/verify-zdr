use confined_boundary::{effects, stream::{Checked, Raw, Step}};
use std::io::{self, Read, Write};
use std::net::TcpStream;

// PRODUCTION_STREAM_IO

#[no_mangle]
pub fn reference_tcp_read(socket: &mut TcpStream, out: &mut [u8], max: usize) -> Result<usize,effects::Error> {
    effects::read_frame(&mut Checked::new(StreamIo(socket)), out, max)
}

#[no_mangle]
pub fn reference_tcp_write(socket: &mut TcpStream, src: &[u8], max: usize) -> Result<(),effects::Error> {
    effects::write_frame(&mut Checked::new(StreamIo(socket)), src, max)
}
