//! Checked authenticated owned-copy loading over single read/allocation/hash primitives.
use vstd::prelude::*;

verus! {
#[derive(Debug, PartialEq, Eq)]
pub enum Read<E> { Progress(usize), Interrupted, Failed(E) }
#[derive(Debug, PartialEq, Eq)]
pub enum Error<E> {
    Empty, TooLarge { expected: usize, maximum: usize }, Truncated,
    TrailingBytes, ReadFailed(E), ProbeFailed(E), DigestMismatch,
}

pub trait Buffer {
    spec fn contents(&self) -> Seq<u8>;
    fn bytes(&self) -> (bytes: &[u8]) ensures bytes@ == self.contents();
}

/// Every method is a single native operation. Allocation returns an exclusively
/// owned private buffer; SHA correctness and software zeroization are explicit
/// primitive premises, not conclusions of the loader's control-flow proof.
pub trait Primitives {
    type Buffer: Buffer;
    type Error;
    spec fn received(&self) -> Seq<u8>;
    spec fn emitted(&self) -> Seq<u8>;
    spec fn allocations(&self) -> nat;
    spec fn clears(&self) -> nat;
    spec fn eof(&self) -> bool;
    spec fn hash_model(bytes: Seq<u8>) -> [u8; 32];

    fn allocate(&mut self, len: usize) -> (buffer: Self::Buffer)
        requires 0 < len <= isize::MAX,
        ensures buffer.contents().len() == len,
            final(self).allocations() == old(self).allocations() + 1,
            final(self).clears() == old(self).clears(),
            final(self).received() == old(self).received(),
            final(self).emitted() == old(self).emitted(),
            final(self).eof() == old(self).eof(),
    ;
    fn read_once(&mut self, buffer: &mut Self::Buffer, offset: usize) -> (step: Read<Self::Error>)
        requires offset < old(buffer).contents().len(),
        ensures final(buffer).contents().len() == old(buffer).contents().len(),
            final(buffer).contents().take(offset as int) == old(buffer).contents().take(offset as int),
            final(self).allocations() == old(self).allocations(),
            final(self).clears() == old(self).clears(),
            final(self).emitted() == old(self).emitted(),
            final(self).eof() == (step is Progress && step->Progress_0 == 0),
            match step {
                Read::Progress(n) => n <= final(buffer).contents().len() - offset
                    && final(self).received() == old(self).received()
                        + final(buffer).contents().subrange(offset as int, offset as int + n),
                _ => final(self).received() == old(self).received(),
            },
    ;
    /// One read into a one-byte wiping probe. A zero result means this read
    /// reported EOF; it does not claim that an attacker can never append later.
    fn probe_once(&mut self) -> (step: Read<Self::Error>)
        ensures final(self).allocations() == old(self).allocations(),
            final(self).clears() == old(self).clears(),
            final(self).emitted() == old(self).emitted(),
            final(self).eof() == (step is Progress && step->Progress_0 == 0),
            match step {
                Read::Progress(n) => n <= 1 && exists|extra: Seq<u8>| extra.len() == n
                    && final(self).received() == old(self).received() + extra,
                _ => final(self).received() == old(self).received(),
            },
    ;
    fn hash(&mut self, buffer: &Self::Buffer) -> (digest: [u8; 32])
        ensures digest == Self::hash_model(buffer.contents()),
            final(self).allocations() == old(self).allocations(),
            final(self).clears() == old(self).clears(),
            final(self).received() == old(self).received(),
            final(self).emitted() == old(self).emitted(),
            final(self).eof() == old(self).eof(),
    ;
    fn clear(&mut self, buffer: &mut Self::Buffer)
        ensures final(buffer).contents().len() == old(buffer).contents().len(),
            forall|i: int| 0 <= i < final(buffer).contents().len() ==> #[trigger] final(buffer).contents()[i] == 0,
            final(self).allocations() == old(self).allocations(),
            final(self).clears() == old(self).clears() + 1,
            final(self).received() == old(self).received(),
            final(self).emitted() == old(self).emitted(),
            final(self).eof() == old(self).eof(),
    ;
}

/// Only `load` can construct this immutable owned capability. There is no
/// mutable borrow, clone, or extraction of its underlying buffer.
pub struct Authenticated<B: Buffer> { buffer: B, digest: [u8; 32] }
impl<B: Buffer> Authenticated<B> {
    pub closed spec fn contents(&self) -> Seq<u8> { self.buffer.contents() }
    pub closed spec fn expected_digest(&self) -> [u8; 32] { self.digest }
    pub fn bytes(&self) -> (bytes: &[u8]) ensures bytes@ == self.contents()
    { self.buffer.bytes() }
    pub fn digest(&self) -> (digest: [u8; 32]) ensures digest == self.expected_digest()
    { self.digest }
}

#[verifier::exec_allows_no_decreases_clause]
fn fill<P: Primitives>(p: &mut P, buffer: &mut P::Buffer) -> (result: Result<(), Error<P::Error>>)
    ensures final(buffer).contents().len() == old(buffer).contents().len(),
        final(p).allocations() == old(p).allocations(), final(p).clears() == old(p).clears(),
        final(p).emitted() == old(p).emitted(),
        result is Ok ==> final(p).received() == old(p).received() + final(buffer).contents(),
{
    let ghost initial = p.received();
    let mut offset = 0usize;
    let len = buffer.bytes().len();
    while offset < len
        invariant offset <= len, len == buffer.contents().len(),
            buffer.contents().len() == old(buffer).contents().len(),
            initial == old(p).received(),
            p.received() == initial + buffer.contents().take(offset as int),
            p.allocations() == old(p).allocations(), p.clears() == old(p).clears(),
            p.emitted() == old(p).emitted(),
    {
        match p.read_once(buffer, offset) {
            Read::Progress(n) => {
                if n == 0 { return Err(Error::Truncated); }
                proof {
                    assert(buffer.contents().take(offset as int + n) =~=
                        buffer.contents().take(offset as int) + buffer.contents().subrange(offset as int, offset as int + n));
                    assert(p.received() =~= initial + buffer.contents().take(offset as int + n));
                }
                offset += n;
            },
            Read::Interrupted => {},
            Read::Failed(error) => { return Err(Error::ReadFailed(error)); },
        }
    }
    proof { assert(buffer.contents().take(len as int) =~= buffer.contents()); }
    Ok(())
}

#[verifier::exec_allows_no_decreases_clause]
fn end<P: Primitives>(p: &mut P) -> (result: Result<(), Error<P::Error>>)
    ensures final(p).allocations() == old(p).allocations(), final(p).clears() == old(p).clears(),
        final(p).emitted() == old(p).emitted(),
        result is Ok ==> final(p).received() == old(p).received() && final(p).eof(),
{
    loop
        invariant p.allocations() == old(p).allocations(), p.clears() == old(p).clears(),
            p.emitted() == old(p).emitted(), p.received() == old(p).received(),
    {
        match p.probe_once() {
            Read::Progress(n) => {
                if n != 0 { return Err(Error::TrailingBytes); }
                proof {
                    let extra = choose|extra: Seq<u8>| extra.len() == 0
                        && p.received() == old(p).received() + extra;
                    assert(extra =~= Seq::<u8>::empty());
                }
                return Ok(());
            },
            Read::Interrupted => {},
            Read::Failed(error) => { return Err(Error::ProbeFailed(error)); },
        }
    }
}

pub fn load<P: Primitives>(p: &mut P, expected: usize, maximum: usize, digest: &[u8; 32])
    -> (result: Result<Authenticated<P::Buffer>, Error<P::Error>>)
    ensures final(p).emitted() == old(p).emitted(),
        expected == 0 || expected > maximum || expected > isize::MAX ==>
            result is Err && final(p).allocations() == old(p).allocations()
                && final(p).received() == old(p).received() && final(p).clears() == old(p).clears(),
        0 < expected <= maximum && expected <= isize::MAX ==>
            final(p).allocations() == old(p).allocations() + 1,
        match result {
            Ok(artifact) => artifact.contents().len() == expected && expected <= maximum
                && artifact.expected_digest() == *digest && P::hash_model(artifact.contents()) == *digest
                && final(p).received() == old(p).received() + artifact.contents()
                && final(p).eof() && final(p).clears() == old(p).clears(),
            Err(_) => final(p).clears() == old(p).clears()
                + (final(p).allocations() - old(p).allocations()),
        },
{
    if expected == 0 { return Err(Error::Empty); }
    let maximum = if maximum > isize::MAX as usize { isize::MAX as usize } else { maximum };
    if expected > maximum { return Err(Error::TooLarge { expected, maximum }); }
    let mut buffer = p.allocate(expected);
    if let Err(error) = fill(p, &mut buffer) {
        p.clear(&mut buffer);
        return Err(error);
    }
    if let Err(error) = end(p) {
        p.clear(&mut buffer);
        return Err(error);
    }
    let actual = p.hash(&buffer);
    if !crate::same_digest(&actual, digest) {
        p.clear(&mut buffer);
        return Err(Error::DigestMismatch);
    }
    proof { assert(actual =~= *digest); }
    Ok(Authenticated { buffer, digest: actual })
}
}
