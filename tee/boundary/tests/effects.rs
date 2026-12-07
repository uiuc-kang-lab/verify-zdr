use confined_boundary::effects::{self, Io};

struct FailingIo { input: Vec<u8>, cursor: usize, output: Vec<u8>, remaining: usize, flush_ok: bool }
impl Io for FailingIo {
    fn read_exact(&mut self, bytes: &mut [u8]) -> bool {
        let n = bytes.len().min(self.input.len() - self.cursor);
        bytes[..n].copy_from_slice(&self.input[self.cursor..self.cursor+n]);
        self.cursor += n;
        n == bytes.len()
    }
    fn write_all(&mut self, bytes: &[u8]) -> bool {
        let n = bytes.len().min(self.remaining);
        self.output.extend_from_slice(&bytes[..n]);
        self.remaining -= n;
        n == bytes.len()
    }
    fn flush(&mut self) -> bool { self.flush_ok }
}
fn io(remaining: usize) -> FailingIo {
    FailingIo { input: Vec::new(), cursor: 0, output: b"prior".to_vec(), remaining, flush_ok: true }
}
#[test]
fn every_partial_write_is_the_exact_frame_prefix() {
    let payload = b"approved packet";
    let mut frame = (payload.len() as u32).to_be_bytes().to_vec();
    frame.extend_from_slice(payload);
    for cut in 0..=frame.len() {
        let mut stream = io(cut);
        let result = effects::write_frame(&mut stream, payload, 1024);
        assert_eq!(result.is_ok(), cut == frame.len());
        assert_eq!(&stream.output[..5], b"prior");
        assert_eq!(&stream.output[5..], &frame[..cut]);
    }
    let mut stream = io(usize::MAX);
    stream.flush_ok = false;
    assert!(effects::write_frame(&mut stream, payload, 1024).is_err());
    assert_eq!(&stream.output[5..], frame);
}
#[test]
fn rejected_length_and_read_failures_add_no_write() {
    for (body, limit) in [(&b""[..], 10), (&b"too large"[..], 8)] {
        let mut stream = io(100);
        assert!(effects::write_frame(&mut stream, body, limit).is_err());
        assert_eq!(&stream.output, b"prior");
    }
    for input in [vec![0,0], vec![0,0,0,0], vec![0,0,0,5,1,2], vec![0,0,1,0]] {
        let mut stream = io(100);
        stream.input = input;
        assert!(effects::read_frame(&mut stream, &mut [0u8;16], 16).is_err());
        assert_eq!(&stream.output, b"prior");
    }
}
