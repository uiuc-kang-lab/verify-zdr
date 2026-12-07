//! Exercise the staged sender against the boundary's ordinary checked stream.
mod contiguous_receipt;
use confined_boundary::stream::{Checked, Raw, Step};
use std::cell::RefCell;

struct Sink<'a> {
    expected: &'a [u8],
    accepted: usize,
    cutoff: usize,
    chunk: usize,
    interrupted: bool,
    stop: Step,
    flush_ok: bool,
    history: &'a RefCell<(Vec<u8>, usize)>,
}

impl Raw for Sink<'_> {
    fn read_once(&mut self, _: &mut [u8]) -> Step {
        panic!("receipt sender attempted to read")
    }

    fn write_once(&mut self, bytes: &[u8]) -> Step {
        assert_eq!(bytes, &self.expected[self.accepted..]);
        if !self.interrupted {
            self.interrupted = true;
            return Step::Interrupted;
        }
        self.interrupted = false;
        let n = self.chunk.min(self.cutoff - self.accepted).min(bytes.len());
        if n == 0 {
            return self.stop;
        }
        self.history.borrow_mut().0.extend_from_slice(&bytes[..n]);
        self.accepted += n;
        Step::Progress(n)
    }

    fn flush_once(&mut self) -> bool {
        self.history.borrow_mut().1 += 1;
        self.flush_ok
    }
}

fn main() {
    let digest = std::array::from_fn(|i| (7 * i + 3) as u8);
    let expected = [&[0, 0, 0, 32][..], &digest[..]].concat();
    for cutoff in 0..=expected.len() {
        for stop in [Step::Failed, Step::Progress(0)] {
            for chunk in [1, 3, 36] {
                for flush_ok in [false, true] {
                    let history = RefCell::new((Vec::new(), 0));
                    let mut io = Checked::new(Sink {
                        expected: &expected, accepted: 0, cutoff, chunk,
                        interrupted: false, stop, flush_ok, history: &history,
                    });
                    let complete = cutoff == expected.len();
                    assert_eq!(contiguous_receipt::send(&mut io, &digest), complete && flush_ok);
                    let (accepted, flushes) = history.into_inner();
                    assert_eq!(accepted, expected[..cutoff]);
                    assert_eq!(flushes, usize::from(complete));
                }
            }
        }
    }
    println!("444 receipt schedules passed");
}
