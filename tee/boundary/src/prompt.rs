//! Bounded trusted-client input from a single caller-owned, preallocated slice.
use vstd::prelude::*;

verus! {

pub enum ReadStep<E> { Bytes(usize), Interrupted, Error(E) }

pub trait Source {
    type Error;
    spec fn received(&self) -> Seq<u8>;
    spec fn eof_count(&self) -> nat;
    spec fn errors(&self) -> Seq<Self::Error>;

    fn read(&mut self, dst: &mut [u8]) -> (step: ReadStep<Self::Error>)
        requires old(dst)@.len() > 0,
        ensures
            final(dst)@.len() == old(dst)@.len(),
            final(self).errors() == match step {
                ReadStep::Error(e) => old(self).errors().push(e),
                _ => old(self).errors(),
            },
            match step {
                ReadStep::Bytes(n) => n <= final(dst)@.len()
                    && final(self).received() == old(self).received() + final(dst)@.take(n as int)
                    && final(self).eof_count() == old(self).eof_count() + (if n == 0 { 1nat } else { 0nat }),
                _ => final(self).received() == old(self).received()
                    && final(self).eof_count() == old(self).eof_count(),
            },
    ;
}

/// Reserve one extra byte in `dst` to distinguish a legal exact-limit prompt
/// followed by EOF from an oversized prompt. None reports a full buffer.
#[verifier::exec_allows_no_decreases_clause]
pub fn read_to_limit<S: Source>(source: &mut S, dst: &mut [u8]) -> (result: Result<Option<usize>, S::Error>)
    ensures
        final(dst)@.len() == old(dst)@.len(),
        final(source).errors() == match result {
            Err(e) => old(source).errors().push(e),
            _ => old(source).errors(),
        },
        match result {
            Ok(Some(n)) => n < final(dst)@.len()
                && final(source).received() == old(source).received() + final(dst)@.take(n as int)
                && final(source).eof_count() == old(source).eof_count() + 1,
            Ok(None) => final(source).received() == old(source).received() + final(dst)@
                && final(source).eof_count() == old(source).eof_count(),
            Err(_) => (exists|n:int| 0 <= n <= final(dst)@.len()
                && final(source).received() == old(source).received() + final(dst)@.take(n))
                && final(source).eof_count() == old(source).eof_count(),
        },
{
    let ghost start = source.received();
    let mut used = 0usize;
    while used < dst.len()
        invariant
            used <= dst@.len(), dst@.len() == old(dst)@.len(),
            start == old(source).received(), source.received() == start + dst@.take(used as int),
            source.eof_count() == old(source).eof_count(), source.errors() == old(source).errors(),
    {
        let ghost prior = dst@;
        let step = source.read(&mut dst[used..]);
        proof { assert(dst@.take(used as int) =~= prior.take(used as int)); }
        match step {
            ReadStep::Bytes(n) => {
                if n == 0 {
                    proof { assert(source.received() == start + dst@.take(used as int)); }
                    return Ok(Some(used));
                }
                proof {
                    assert(dst@.take((used + n) as int) =~=
                        prior.take(used as int) + dst@.subrange(used as int, dst@.len() as int).take(n as int));
                }
                used += n;
            },
            ReadStep::Interrupted => {},
            ReadStep::Error(e) => {
                proof { assert(source.received() == start + dst@.take(used as int)); }
                return Err(e);
            },
        }
    }
    proof { assert(dst@.take(used as int) =~= dst@); }
    Ok(None)
}
}
