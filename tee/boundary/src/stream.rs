//! Checked retry and byte-accounting for stream I/O. Only one-call native
//! operations are trusted; interrupted calls need not eventually make progress.
use vstd::prelude::*;
use crate::effects;
#[cfg(verus_keep_ghost)]
use crate::effects::Io;

verus! {

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Step { Progress(usize), Interrupted, Failed }

/// Narrow native premise: a successful call transfers exactly its reported
/// prefix; an error transfers nothing. This is the recv/send interpretation,
/// not a promise about arbitrary user-provided implementations of Read/Write.
pub trait Raw {
    spec fn observed(&self) -> Seq<u8>;
    spec fn received(&self) -> Seq<u8>;

    fn read_once(&mut self, bytes: &mut [u8]) -> (step: Step)
        ensures final(bytes)@.len() == old(bytes)@.len(),
            final(self).observed() == old(self).observed(),
            match step {
                Step::Progress(n) => n <= final(bytes)@.len()
                    && final(self).received() == old(self).received() + final(bytes)@.take(n as int),
                _ => final(self).received() == old(self).received(),
            },
    ;
    fn write_once(&mut self, bytes: &[u8]) -> (step: Step)
        ensures final(self).received() == old(self).received(),
            match step {
                Step::Progress(n) => n <= bytes@.len()
                    && final(self).observed() == old(self).observed() + bytes@.take(n as int),
                _ => final(self).observed() == old(self).observed(),
            },
    ;
    fn flush_once(&mut self) -> (ok: bool)
        ensures final(self).received() == old(self).received(),
            final(self).observed() == old(self).observed(),
    ;
}

/// No termination claim: an adversarial stream may interrupt forever. Every
/// finite execution prefix preserves all previously received/written bytes.
#[verifier::exec_allows_no_decreases_clause]
pub fn read_exact<S: Raw>(stream: &mut S, bytes: &mut [u8]) -> (ok: bool)
    ensures final(bytes)@.len() == old(bytes)@.len(),
        final(stream).observed() == old(stream).observed(),
        exists|n: int| 0 <= n <= final(bytes)@.len()
            && (ok <==> n == final(bytes)@.len())
            && final(stream).received() == old(stream).received() + final(bytes)@.take(n),
        ok ==> final(stream).received() == old(stream).received() + final(bytes)@,
{
    let ghost initial = stream.received();
    let mut offset = 0usize;
    while offset < bytes.len()
        invariant 0 <= offset <= bytes@.len(), bytes@.len() == old(bytes)@.len(),
            initial == old(stream).received(),
            stream.observed() == old(stream).observed(),
            stream.received() == initial + bytes@.take(offset as int),
    {
        let ghost prior = bytes@;
        let step = stream.read_once(&mut bytes[offset..]);
        proof { assert(bytes@.take(offset as int) =~= prior.take(offset as int)); }
        match step {
            Step::Progress(n) => {
                if n == 0 {
                    proof { assert(stream.received() == initial + bytes@.take(offset as int)); }
                    return false;
                }
                proof {
                    assert(bytes@.take((offset + n) as int) =~=
                        bytes@.take(offset as int) + bytes@.subrange(offset as int, bytes@.len() as int).take(n as int));
                    assert(stream.received() =~= initial + bytes@.take((offset + n) as int));
                }
                offset += n;
            },
            Step::Interrupted => {},
            Step::Failed => {
                proof { assert(stream.received() == initial + bytes@.take(offset as int)); }
                return false;
            },
        }
    }
    proof { assert(bytes@.take(offset as int) =~= bytes@); }
    true
}

#[verifier::exec_allows_no_decreases_clause]
pub fn write_all<S: Raw>(stream: &mut S, bytes: &[u8]) -> (ok: bool)
    ensures final(stream).received() == old(stream).received(),
        effects::extension(old(stream).observed(), final(stream).observed(), bytes@),
        ok ==> final(stream).observed() == old(stream).observed() + bytes@,
{
    let ghost initial = stream.observed();
    let mut offset = 0usize;
    while offset < bytes.len()
        invariant 0 <= offset <= bytes@.len(),
            initial == old(stream).observed(),
            stream.received() == old(stream).received(),
            stream.observed() == initial + bytes@.take(offset as int),
    {
        let step = stream.write_once(&bytes[offset..]);
        match step {
            Step::Progress(n) => {
                if n == 0 { return false; }
                proof {
                    assert(bytes@.take((offset + n) as int) =~=
                        bytes@.take(offset as int) + bytes@.subrange(offset as int, bytes@.len() as int).take(n as int));
                    assert(stream.observed() =~= initial + bytes@.take((offset + n) as int));
                }
                offset += n;
            },
            Step::Interrupted => {},
            Step::Failed => { return false; },
        }
    }
    proof { assert(bytes@.take(offset as int) =~= bytes@); }
    true
}

pub struct Checked<S: Raw> { inner: S }
impl<S: Raw> Checked<S> {
    pub closed spec fn source(&self) -> S { self.inner }
    pub fn new(inner: S) -> (checked: Self)
        ensures checked.source() == inner, checked.observed() == inner.observed(), checked.received() == inner.received(),
    { Self { inner } }
}

impl<S: Raw> effects::Io for Checked<S> {
    closed spec fn observed(&self) -> Seq<u8> { self.inner.observed() }
    closed spec fn received(&self) -> Seq<u8> { self.inner.received() }
    fn read_exact(&mut self, bytes: &mut [u8]) -> bool { read_exact(&mut self.inner, bytes) }
    fn write_all(&mut self, bytes: &[u8]) -> bool { write_all(&mut self.inner, bytes) }
    fn flush(&mut self) -> bool { self.inner.flush_once() }
}
}
