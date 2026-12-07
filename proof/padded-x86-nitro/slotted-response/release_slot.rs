//! Guest-side gate for the single fixed-width request following the handshake.
use std::io::{self, Read, Write};
use std::time::{Duration, Instant};

pub(super) const RESPONSE_DELAY: Duration = Duration::from_millis(2200);

pub(super) struct ReleaseSlot<'a, S> {
    stream: &'a mut S,
    remaining: usize,
    deadline: Option<Instant>,
    released: bool,
}

impl<'a, S> ReleaseSlot<'a, S> {
    pub(super) fn new(stream: &'a mut S, request_bytes: usize) -> Self {
        assert!(request_bytes > 0);
        Self { stream, remaining: request_bytes, deadline: None, released: false }
    }

    // Also used on ordinary error returns before the first write, so a fully
    // received but refused request cannot close the stream early on that path.
    pub(super) fn wait_if_armed(&mut self) {
        if self.released { return; }
        if let Some(deadline) = self.deadline {
            while let Some(left) = deadline.checked_duration_since(Instant::now()) {
                if left.is_zero() { break; }
                std::thread::sleep(left);
            }
            self.released = true;
        }
    }
}

impl<S: Read> Read for ReleaseSlot<'_, S> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.stream.read(buf)?;
        if self.remaining > 0 {
            if n > self.remaining {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "request frame overread"));
            }
            self.remaining -= n;
            if self.remaining == 0 {
                self.deadline = Some(Instant::now() + RESPONSE_DELAY);
            }
        }
        Ok(n)
    }
}

impl<S: Write> Write for ReleaseSlot<'_, S> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if self.deadline.is_none() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "response before complete request"));
        }
        self.wait_if_armed();
        self.stream.write(bytes)
    }

    fn flush(&mut self) -> io::Result<()> {
        if self.deadline.is_none() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "flush before complete request"));
        }
        self.wait_if_armed();
        self.stream.flush()
    }
}
