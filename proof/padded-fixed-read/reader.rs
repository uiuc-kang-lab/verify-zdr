//! Read one caller-sized padded frame, including the public four-byte prefix.
use confined_boundary::effects::Io;
use vstd::prelude::*;

verus! {
pub open spec fn consumed(before:Seq<u8>,after:Seq<u8>,wire:Seq<u8>,complete:bool)->bool {
    let k=after.len() as int-before.len() as int;
    &&& 0<=k<=wire.len()
    &&& complete==(k==wire.len())
    &&& after==before+wire.take(k)
}

pub fn read<I:Io>(io:&mut I,wire:&mut[u8])->(complete:bool)
    ensures final(io).observed()==old(io).observed(),final(wire).len()==old(wire).len(),
        consumed(old(io).received(),final(io).received(),final(wire)@,complete),
        complete ==> final(io).received()==old(io).received()+final(wire)@,
{
    let complete=io.read_exact(wire);
    proof {
        let k=choose|k:int| 0<=k<=wire.len() && (complete <==> k==wire.len())
            && io.received()==old(io).received()+wire@.take(k);
        assert(io.received().len()==old(io).received().len()+k);
        if complete {assert(wire@.take(k) =~= wire@);}
    }
    complete
}
}
