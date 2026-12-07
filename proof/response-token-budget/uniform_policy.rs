//! Install the same rank table for every one-token request with the given public cap.
use crate::singleton::Support;
use crate::weighted::{self, Policy, WORDS};
use vstd::prelude::*;

verus! {

pub open spec fn ordered(t: Seq<usize>, n: nat) -> bool {
    &&& t.len() == n
    &&& forall|i: int| 0 <= i < n ==> #[trigger] t[i] == i
}

pub fn install(support: &Support, cap: u32) -> (out: Option<Policy<'_>>)
    requires support.valid(),
    ensures
        out.is_some() == (cap <= 61_440),
        out matches Some(p) ==> p.support() == support && p.cap() == cap
            && ordered(p.tickets(), support.eligible(cap)),
{
    if cap > 61_440 {
        return None;
    }
    let n = support.count(cap);
    let mut tickets = Vec::<usize>::new();
    while tickets.len() < n
        invariant tickets.len() <= n, ordered(tickets@, tickets.len() as nat),
        decreases n - tickets.len(),
    {
        let rank = tickets.len();
        tickets.push(rank);
    }
    assert(weighted::eligible(support, cap, tickets@));
    Policy::install(support, cap, tickets)
}

proof fn occurrences(t: Seq<usize>, rank: usize, end: nat)
    requires ordered(t, t.len()), end <= t.len(),
    ensures weighted::occurrences(t, rank, end) == if rank < end { 1nat } else { 0nat },
    decreases end,
{
    if end > 0 {
        let previous = (end - 1) as nat;
        occurrences(t, rank, previous);
        assert(t[previous as int] == previous);
    }
}

/// Each eligible rank has either the quotient or the quotient plus one word.
pub proof fn rank_words(t: Seq<usize>, rank: usize)
    requires ordered(t, t.len()), 0 < t.len() <= WORDS, rank < t.len(),
    ensures weighted::draws(t, rank, 65536) ==
        65536nat / t.len() + if rank < 65536nat % t.len() { 1nat } else { 0nat },
{
    weighted::cycles(t, rank, 65536);
    occurrences(t, rank, t.len());
    occurrences(t, rank, 65536nat % t.len());
}

}
