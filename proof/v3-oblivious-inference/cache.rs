//! Candidate cache layout: one contiguous lane across all public token slots.
//! The recorded address is the word index for both the read and the write.
use vstd::prelude::*;

verus! {
fn select(take: bool, previous: u32, value: u32) -> (out: u32)
    ensures out == if take { value } else { previous },
{
    let mask = 0u32.wrapping_sub(take as u32);
    let out = (previous & !mask) | (value & mask);
    assert(out == if take { value } else { previous }) by(bit_vector)
        requires mask == 0u32.wrapping_sub(take as u32),
            out == (previous & !mask) | (value & mask);
    out
}

pub fn store_lane(lane: &mut [u32], position: usize, active: bool, value: u32)
    -> (accesses: Ghost<Seq<int>>)
    ensures
        final(lane).len() == old(lane).len(),
        forall|j: int| 0 <= j < final(lane).len() ==>
            #[trigger] final(lane)@[j] == if active && j == position {
                value
            } else { old(lane)@[j] },
        accesses@ == Seq::new(old(lane).len() as nat, |i: int| i),
{
    let mut i = 0usize;
    let ghost mut trace = Seq::<int>::empty();
    while i < lane.len()
        invariant
            i <= lane.len(), lane.len() == old(lane).len(),
            trace.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] trace[j] == j,
            forall|j: int| 0 <= j < lane.len() ==> #[trigger] lane@[j] ==
                if j < i && active && j == position { value } else { old(lane)@[j] },
        decreases lane.len() - i,
    {
        let previous = lane[i];
        lane[i] = select(active & (i == position), previous, value);
        proof { trace = trace.push(i as int); }
        i += 1;
    }
    assert(trace =~= Seq::new(lane.len() as nat, |j: int| j));
    Ghost(trace)
}

// A public cut after any number of completed read/write pairs.
pub proof fn stopped_prefix(left: Seq<int>, right: Seq<int>, width: nat, cut: nat)
    requires left == Seq::new(width, |i: int| i), right == Seq::new(width, |i: int| i),
        cut <= width,
    ensures left.take(cut as int) == right.take(cut as int),
{}
}
