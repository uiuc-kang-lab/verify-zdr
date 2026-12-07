//! Checked entropy fill and fail-closed source state; native NSM calls remain primitives.
use vstd::prelude::*;

verus! {
pub trait Chunk {
    spec fn contents(&self) -> Seq<u8>;
    fn bytes(&self) -> (bytes: &[u8]) ensures bytes@ == self.contents();
}

pub trait Source {
    type Chunk: Chunk;
    spec fn supplied(&self) -> Seq<u8>;
    spec fn calls(&self) -> nat;
    spec fn chunks(&self) -> nat;
    spec fn wiped(&self) -> nat;
    spec fn output_wipes(&self) -> nat;

    /// One decoded NSM reply. Some is precisely GetRandom, including an empty
    /// reply. Other/error replies are None. No entropy quality is assumed here.
    fn request(&mut self) -> (reply: Option<Self::Chunk>)
        ensures final(self).calls() == old(self).calls() + 1,
            final(self).wiped() == old(self).wiped(),
            final(self).output_wipes() == old(self).output_wipes(),
            match reply {
                Some(chunk) => final(self).supplied() == old(self).supplied() + chunk.contents()
                    && final(self).chunks() == old(self).chunks() + 1,
                None => final(self).supplied() == old(self).supplied()
                    && final(self).chunks() == old(self).chunks(),
            },
    ;
    fn wipe_chunk(&mut self, chunk: &mut Self::Chunk)
        ensures final(chunk).contents().len() == old(chunk).contents().len(),
            forall|i: int| 0 <= i < final(chunk).contents().len() ==> #[trigger] final(chunk).contents()[i] == 0,
            final(self).wiped() == old(self).wiped() + 1,
            final(self).calls() == old(self).calls(), final(self).chunks() == old(self).chunks(),
            final(self).supplied() == old(self).supplied(),
            final(self).output_wipes() == old(self).output_wipes(),
    ;
    fn wipe_output(&mut self, output: &mut [u8])
        ensures final(output)@.len() == old(output)@.len(),
            forall|i: int| 0 <= i < final(output)@.len() ==> #[trigger] final(output)@[i] == 0,
            final(self).output_wipes() == old(self).output_wipes() + 1,
            final(self).calls() == old(self).calls(), final(self).chunks() == old(self).chunks(),
            final(self).supplied() == old(self).supplied(), final(self).wiped() == old(self).wiped(),
    ;
}

/// Successful output is exactly the requested prefix of the actual random
/// reply bytes. Any empty/invalid/error reply poisons this source permanently
/// and clears the complete destination, including bytes from prior replies.
pub fn fill<S: Source>(source: &mut S, failed: &mut bool, output: &mut [u8]) -> (ok: bool)
    ensures final(output)@.len() == old(output)@.len(),
        *final(failed) == (*old(failed) || !ok),
        final(source).calls() <= old(source).calls() + old(output)@.len(),
        final(source).wiped() - old(source).wiped() == final(source).chunks() - old(source).chunks(),
        final(source).output_wipes() == old(source).output_wipes() + if ok { 0nat } else { 1nat },
        *old(failed) ==> final(source).calls() == old(source).calls()
            && final(source).supplied() == old(source).supplied(),
        !ok ==> forall|i: int| 0 <= i < final(output)@.len() ==> #[trigger] final(output)@[i] == 0,
        ok ==> !*old(failed) && final(source).supplied().len() >= old(source).supplied().len() + final(output)@.len()
            && final(source).supplied().take(old(source).supplied().len() as int) == old(source).supplied()
            && final(output)@ == final(source).supplied().subrange(old(source).supplied().len() as int,
                old(source).supplied().len() as int + final(output)@.len()),
{
    if *failed {
        source.wipe_output(output);
        return false;
    }
    let ghost initial = source.supplied();
    let ghost mut seen = Seq::<u8>::empty();
    let mut offset = 0usize;
    while offset < output.len()
        invariant output@.len() == old(output)@.len(), offset <= output@.len(),
            !*failed, !*old(failed), initial == old(source).supplied(),
            source.supplied() == initial + seen,
            seen.len() >= offset, offset < output@.len() ==> seen.len() == offset,
            output@.take(offset as int) == seen.take(offset as int),
            source.calls() <= old(source).calls() + offset,
            source.wiped() - old(source).wiped() == source.chunks() - old(source).chunks(),
            source.output_wipes() == old(source).output_wipes(),
        decreases output.len() - offset,
    {
        let mut chunk = match source.request() {
            Some(chunk) => chunk,
            None => {
                *failed = true;
                source.wipe_output(output);
                return false;
            },
        };
        let ghost prior = output@;
        let ghost incoming = chunk.contents();
        let bytes = chunk.bytes();
        let remaining = output.len() - offset;
        let n = if bytes.len() < remaining { bytes.len() } else { remaining };
        if n == 0 {
            source.wipe_chunk(&mut chunk);
            *failed = true;
            source.wipe_output(output);
            return false;
        }
        output[offset..offset + n].copy_from_slice(&bytes[..n]);
        source.wipe_chunk(&mut chunk);
        proof {
            assert(output@.take(offset as int) =~= prior.take(offset as int));
            assert(output@.subrange(offset as int, offset as int + n) =~= incoming.take(n as int));
            assert(output@.take(offset as int + n) =~= seen + incoming.take(n as int));
            assert((seen + incoming).take(offset as int + n) =~= seen + incoming.take(n as int));
        }
        proof { seen = seen + incoming; }
        offset += n;
    }
    proof {
        assert(output@.take(offset as int) =~= output@);
        assert((initial + seen).take(initial.len() as int) =~= initial);
        assert((initial + seen).subrange(initial.len() as int, initial.len() as int + output@.len()) =~= output@);
    }
    true
}
}
