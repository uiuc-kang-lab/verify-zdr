#[path = "release_slot.rs"]
mod release_slot;

use release_slot::{ReleaseSlot, RESPONSE_DELAY};
use std::io::{self, Cursor, Read, Write};
use std::time::{Duration, Instant};

#[derive(Default)]
struct Transport {
    input: Cursor<Vec<u8>>,
    output: Vec<u8>,
    first_write: Option<Instant>,
}

impl Read for Transport {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> { self.input.read(buf) }
}

impl Write for Transport {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.first_write.get_or_insert_with(Instant::now);
        let n = bytes.len().min(2);
        self.output.extend_from_slice(&bytes[..n]);
        Ok(n)
    }
    fn flush(&mut self) -> io::Result<()> { Ok(()) }
}

#[test]
fn incomplete_request_cannot_write_or_flush() {
    let mut io = Transport { input: Cursor::new(vec![1]), ..Transport::default() };
    let mut slot = ReleaseSlot::new(&mut io, 2);
    assert_eq!(slot.read(&mut [0; 1]).unwrap(), 1);
    assert_eq!(slot.read(&mut [0; 1]).unwrap(), 0);
    assert!(slot.write(b"early").is_err());
    assert!(slot.flush().is_err());
    slot.wait_if_armed();
    assert!(io.first_write.is_none());
}

#[test]
fn short_writes_and_receipt_read_survive_the_slot() {
    let mut io = Transport { input: Cursor::new(vec![1, 2, 3]), ..Transport::default() };
    let mut slot = ReleaseSlot::new(&mut io, 2);
    slot.read_exact(&mut [0; 1]).unwrap();
    let before_final_read = Instant::now();
    slot.read_exact(&mut [0; 1]).unwrap();
    slot.write_all(b"sealed result").unwrap();
    slot.flush().unwrap();
    let mut receipt = [0; 1];
    slot.read_exact(&mut receipt).unwrap();
    assert_eq!(receipt, [3]);
    assert!(io.first_write.unwrap() >= before_final_read + RESPONSE_DELAY);
    assert_eq!(io.output, b"sealed result");
}

#[test]
fn ordinary_refusal_waits_after_full_input() {
    let mut io = Transport { input: Cursor::new(vec![1]), ..Transport::default() };
    let mut slot = ReleaseSlot::new(&mut io, 1);
    let before = Instant::now();
    slot.read_exact(&mut [0; 1]).unwrap();
    slot.wait_if_armed();
    assert!(before.elapsed() >= RESPONSE_DELAY);
    assert!(io.first_write.is_none());
}

#[test]
fn late_result_is_preserved() {
    let mut io = Transport { input: Cursor::new(vec![1]), ..Transport::default() };
    let mut slot = ReleaseSlot::new(&mut io, 1);
    slot.read_exact(&mut [0; 1]).unwrap();
    std::thread::sleep(RESPONSE_DELAY + Duration::from_millis(1));
    slot.write_all(b"late").unwrap();
    assert_eq!(io.output, b"late");
}
