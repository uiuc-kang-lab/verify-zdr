//! Service-side gate for one fixed request and its first visible response.
use std::io::{self, Read, Write};

use std::time::{Duration, Instant};

const DELAY: Duration = Duration::from_secs(180);

enum Gate {
    Receiving(usize),
    Waiting(Instant),
    Open,
    Failed,
}

pub struct ResponseStream<'a, S> {
    stream: &'a mut S,
    gate: Gate,
}

impl<'a, S> ResponseStream<'a, S> {
    pub fn new(stream: &'a mut S, request_bytes: usize) -> Self {
        Self { stream, gate: Gate::Receiving(request_bytes) }
    }

    fn arm(&mut self) -> io::Result<()> {
        self.gate = Gate::Failed;
        let at = Instant::now().checked_add(DELAY)
            .ok_or_else(|| io::Error::other("response deadline overflow"))?;
        self.gate = Gate::Waiting(at);
        Ok(())
    }

    #[inline(never)]
    fn release(&mut self) -> io::Result<()> {
        match &self.gate {
            Gate::Open => return Ok(()),
            Gate::Waiting(at) => while let Some(left) = at.checked_duration_since(Instant::now()) {
                if left.is_zero() { break; }
                std::thread::sleep(left);
            },
            _ => return Err(io::Error::other("response gate unavailable")),
        }
        self.gate = Gate::Open;
        Ok(())
    }

    // A full request that gets refused still waits before returning to the
    // service's socket owner. A truncated public request has no armed target.
    pub fn finish(&mut self) -> io::Result<()> {
        if matches!(self.gate, Gate::Receiving(_)) { Ok(()) } else { self.release() }
    }
}

impl<S: Read> Read for ResponseStream<'_, S> {
    fn read(&mut self, bytes: &mut [u8]) -> io::Result<usize> {
        match self.gate {
            Gate::Receiving(left) => {
                let limit = bytes.len().min(left);
                let n = self.stream.read(&mut bytes[..limit])?;
                if n > limit { return Err(io::Error::other("read exceeds request slice")); }
                if n == left {
                    self.arm()?;
                } else {
                    self.gate = Gate::Receiving(left - n);
                }
                Ok(n)
            }
            Gate::Open => self.stream.read(bytes),
            _ => Err(io::Error::other("unexpected read before response")),
        }
    }
}

impl<S: Write> Write for ResponseStream<'_, S> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.release()?;
        self.stream.write(bytes)
    }
    fn flush(&mut self) -> io::Result<()> {
        self.release()?;
        self.stream.flush()
    }
}
