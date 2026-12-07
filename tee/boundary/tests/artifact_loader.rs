use confined_boundary::artifact_loader::{self as loader, Buffer, Primitives, Read};
use std::{cell::RefCell, rc::Rc};

#[derive(Default)]
struct Stats { allocations: usize, reads: usize, probes: usize, hashes: usize, clears: usize, dropped: Vec<Vec<u8>> }
struct Owned { bytes: Vec<u8>, stats: Rc<RefCell<Stats>> }
impl Buffer for Owned { fn bytes(&self) -> &[u8] { &self.bytes } }
impl Drop for Owned { fn drop(&mut self) { self.stats.borrow_mut().dropped.push(self.bytes.clone()); } }
struct Source {
    input: Vec<u8>, offset: usize, chunk: usize, fail_at: Option<usize>, eof_at: Option<usize>,
    probe_error: bool, interrupt_reads: bool, interrupted: bool, interrupt_probe: bool,
    stats: Rc<RefCell<Stats>>,
}
fn digest(bytes: &[u8]) -> [u8; 32] { [bytes.iter().fold(0u8, |sum, b| sum.wrapping_add(*b)); 32] }
fn source(input: &[u8]) -> Source {
    Source { input: input.to_vec(), offset: 0, chunk: usize::MAX, fail_at: None, eof_at: None,
        probe_error: false, interrupt_reads: false, interrupted: false, interrupt_probe: false,
        stats: Rc::new(RefCell::new(Stats::default())) }
}
impl Primitives for Source {
    type Buffer = Owned;
    type Error = &'static str;
    fn allocate(&mut self, len: usize) -> Owned {
        self.stats.borrow_mut().allocations += 1;
        Owned { bytes: vec![0xa5; len], stats: self.stats.clone() }
    }
    fn read_once(&mut self, buffer: &mut Owned, offset: usize) -> Read<&'static str> {
        self.stats.borrow_mut().reads += 1;
        if self.interrupt_reads {
            self.interrupted = !self.interrupted;
            if self.interrupted { buffer.bytes[offset..].fill(0xee); return Read::Interrupted; }
        }
        if self.fail_at == Some(self.offset) { return Read::Failed("read"); }
        if self.eof_at == Some(self.offset) { return Read::Progress(0); }
        let n = (buffer.bytes.len() - offset).min(self.chunk).min(self.input.len() - self.offset)
            .min(self.fail_at.unwrap_or(usize::MAX) - self.offset)
            .min(self.eof_at.unwrap_or(usize::MAX) - self.offset);
        buffer.bytes[offset..offset + n].copy_from_slice(&self.input[self.offset..self.offset + n]);
        self.offset += n;
        Read::Progress(n)
    }
    fn probe_once(&mut self) -> Read<&'static str> {
        self.stats.borrow_mut().probes += 1;
        if self.interrupt_probe { self.interrupt_probe = false; return Read::Interrupted; }
        if self.probe_error { return Read::Failed("probe"); }
        let n = usize::from(self.offset < self.input.len());
        self.offset += n;
        Read::Progress(n)
    }
    fn hash(&mut self, buffer: &Owned) -> [u8; 32] {
        self.stats.borrow_mut().hashes += 1;
        digest(&buffer.bytes)
    }
    fn clear(&mut self, buffer: &mut Owned) {
        self.stats.borrow_mut().clears += 1;
        buffer.bytes.fill(0);
    }
}

#[test]
fn authenticates_exact_owned_copy_through_short_and_interrupted_reads() {
    let mut source = source(b"model");
    source.chunk = 1;
    source.interrupt_reads = true;
    source.interrupt_probe = true;
    let artifact = loader::load(&mut source, 5, 5, &digest(b"model")).unwrap();
    source.input.fill(b'x');
    assert_eq!(artifact.bytes(), b"model");
    assert_eq!(artifact.digest(), digest(b"model"));
    let stats = source.stats.borrow();
    assert_eq!((stats.allocations, stats.reads, stats.probes, stats.hashes, stats.clears), (1, 10, 2, 1, 0));
}

#[test]
fn invalid_lengths_make_no_allocation_or_read() {
    for (expected, maximum) in [(0, 1), (4, 3), (usize::MAX, usize::MAX)] {
        let mut source = source(b"model");
        assert!(loader::load(&mut source, expected, maximum, &[0; 32]).is_err());
        let stats = source.stats.borrow();
        assert_eq!((stats.allocations, stats.reads, stats.probes, stats.hashes, stats.clears), (0, 0, 0, 0, 0));
    }
}

#[test]
fn every_partial_read_error_or_eof_clears_before_drop_and_never_hashes() {
    for cut in 0..5 {
        for failure in [false, true] {
            let mut source = source(b"model");
            if failure { source.fail_at = Some(cut); } else { source.eof_at = Some(cut); }
            let result = loader::load(&mut source, 5, 5, &digest(b"model"));
            assert!(matches!(result, Err(loader::Error::ReadFailed("read"))) == failure);
            if !failure { assert!(matches!(result, Err(loader::Error::Truncated))); }
            let stats = source.stats.borrow();
            assert_eq!((stats.allocations, stats.probes, stats.hashes, stats.clears), (1, 0, 0, 1));
            assert_eq!(stats.dropped, vec![vec![0; 5]]);
        }
    }
}

#[test]
fn trailing_data_and_probe_errors_clear_without_hashing() {
    for probe_error in [false, true] {
        let mut source = source(b"model-extra");
        source.probe_error = probe_error;
        let result = loader::load(&mut source, 5, 5, &digest(b"model"));
        if probe_error { assert!(matches!(result, Err(loader::Error::ProbeFailed("probe")))); }
        else { assert!(matches!(result, Err(loader::Error::TrailingBytes))); }
        let stats = source.stats.borrow();
        assert_eq!((stats.probes, stats.hashes, stats.clears), (1, 0, 1));
        assert_eq!(stats.dropped, vec![vec![0; 5]]);
    }
}

#[test]
fn hash_mismatch_clears_the_actual_owned_copy() {
    let mut source = source(b"model");
    assert!(matches!(loader::load(&mut source, 5, 5, &[0; 32]), Err(loader::Error::DigestMismatch)));
    let stats = source.stats.borrow();
    assert_eq!((stats.probes, stats.hashes, stats.clears), (1, 1, 1));
    assert_eq!(stats.dropped, vec![vec![0; 5]]);
}
