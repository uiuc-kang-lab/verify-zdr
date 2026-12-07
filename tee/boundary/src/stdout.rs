//! Authorized plaintext output on the trusted client.
use vstd::prelude::*;

verus! {

/// The CLI obtains this value only for a complete authenticated response.
pub struct CompleteBody<'a> { bytes: &'a [u8] }

pub fn authorize(complete: bool, bytes: &[u8]) -> (body: Option<CompleteBody<'_>>)
    ensures body.is_some() == complete,
        match body { Some(body) => body.payload() == bytes@, None => true },
{
    if complete { Some(CompleteBody { bytes }) } else { None }
}

pub enum WriteStep<E> { Bytes(usize), Interrupted, Error(E) }
pub enum ReleaseError<E> { WriteZero, Write(E), Flush(E) }

/// One successful native write accepts exactly its reported prefix. A flush
/// reports completion separately from acceptance of those bytes.
pub trait Sink {
    type Error;
    spec fn written(&self) -> Seq<u8>;
    spec fn errors(&self) -> Seq<Self::Error>;
    spec fn zero_writes(&self) -> nat;
    spec fn flushes(&self) -> nat;

    fn write(&mut self, bytes: &[u8]) -> (step: WriteStep<Self::Error>)
        requires bytes@.len() > 0,
        ensures
            final(self).flushes() == old(self).flushes(),
            final(self).zero_writes() == old(self).zero_writes()
                + match step { WriteStep::Bytes(0) => 1nat, _ => 0nat },
            final(self).errors() == match step {
                WriteStep::Error(e) => old(self).errors().push(e),
                _ => old(self).errors(),
            },
            match step {
                WriteStep::Bytes(n) => n <= bytes@.len()
                    && final(self).written() == old(self).written() + bytes@.take(n as int),
                _ => final(self).written() == old(self).written(),
            },
    ;

    fn flush(&mut self) -> (result: Result<(), Self::Error>)
        ensures
            final(self).written() == old(self).written(),
            final(self).zero_writes() == old(self).zero_writes(),
            final(self).flushes() == old(self).flushes() + 1,
            final(self).errors() == match result {
                Err(e) => old(self).errors().push(e),
                Ok(()) => old(self).errors(),
            },
    ;
}

impl<'a> CompleteBody<'a> {
    pub closed spec fn payload(&self) -> Seq<u8> { self.bytes@ }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn write_to<S: Sink>(self, sink: &mut S) -> (result: Result<(), ReleaseError<S::Error>>)
        ensures
            final(sink).zero_writes() == old(sink).zero_writes()
                + match result { Err(ReleaseError::WriteZero) => 1nat, _ => 0nat },
            final(sink).errors() == match result {
                Err(ReleaseError::Write(e)) | Err(ReleaseError::Flush(e)) => old(sink).errors().push(e),
                _ => old(sink).errors(),
            },
            match result {
                Ok(()) | Err(ReleaseError::Flush(_)) =>
                    final(sink).written() == old(sink).written() + self.payload()
                    && final(sink).flushes() == old(sink).flushes() + 1,
                _ => (exists|n: int| 0 <= n < self.payload().len()
                      && final(sink).written() == old(sink).written() + self.payload().take(n))
                    && final(sink).flushes() == old(sink).flushes(),
            },
    {
        let bytes = self.bytes;
        let mut offset = 0usize;
        while offset < bytes.len()
            invariant offset <= bytes@.len(), bytes@ == self.payload(),
                sink.written() == old(sink).written() + bytes@.take(offset as int),
                sink.flushes() == old(sink).flushes(), sink.errors() == old(sink).errors(),
                sink.zero_writes() == old(sink).zero_writes(),
        {
            match sink.write(&bytes[offset..]) {
                WriteStep::Bytes(n) => {
                    if n == 0 {
                        proof { assert(sink.written() == old(sink).written() + self.payload().take(offset as int)); }
                        return Err(ReleaseError::WriteZero);
                    }
                    proof {
                        assert(bytes@.take((offset + n) as int) =~= bytes@.take(offset as int)
                            + bytes@.subrange(offset as int, bytes@.len() as int).take(n as int));
                        assert(sink.written() =~= old(sink).written() + bytes@.take((offset + n) as int));
                    }
                    offset += n;
                },
                WriteStep::Interrupted => {},
                WriteStep::Error(e) => {
                    proof { assert(sink.written() == old(sink).written() + self.payload().take(offset as int)); }
                    return Err(ReleaseError::Write(e));
                },
            }
        }
        proof { assert(bytes@.take(offset as int) =~= bytes@); }
        match sink.flush() {
            Ok(()) => Ok(()),
            Err(e) => Err(ReleaseError::Flush(e)),
        }
    }
}
}
