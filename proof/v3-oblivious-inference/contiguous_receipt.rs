//! Submit the framed receipt through one write cursor, retaining the local flush.
use confined_boundary::effects::{self,Io};
use vstd::prelude::*;

verus! {
#[inline(never)]
pub(super) fn send<I:Io>(io:&mut I,digest:&[u8;32])->(ok:bool)
    ensures final(io).received()==old(io).received(),
        effects::extension(old(io).observed(),final(io).observed(),effects::frame(digest@)),
        ok ==> final(io).observed()==old(io).observed()+effects::frame(digest@),
{
    let mut framed=[0u8;36];
    confined_boundary::offer::write_word(&mut framed,0,32);
    let ghost header=framed@;
    confined_boundary::preimage::copy_at(&mut framed,4,digest);
    assert forall|i:int| 0<=i<36 implies framed@[i]==effects::frame(digest@)[i] by {
        if i<4 {
            assert(header.subrange(0,4)[i]==header[i]);
        } else {
            assert(framed@.subrange(4,36)[i-4]==framed@[i]);
        }
    }
    assert(framed@ =~= effects::frame(digest@));
    io.write_all(&framed) && io.flush()
}
}
