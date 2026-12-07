//! Completeness of the finite sweep for one threshold shared across environments.
use crate::response_choice::below;
use vstd::prelude::*;

verus! {

// The code uses None to admit every u64 word, including the largest.
pub open spec fn cutoff(limit: Option<u64>) -> int {
    match limit { None => u64::MAX as int + 1, Some(n) => n as int }
}

pub open spec fn encode(n: int) -> Option<u64> {
    if n > u64::MAX as int { None } else { Some(n as u64) }
}

pub open spec fn representative(words: Seq<u64>, limit: Option<u64>) -> int
    decreases words.len(),
{
    if words.len() == 0 { 0 }
    else {
        let prior = representative(words.drop_last(), limit);
        let next = words.last() as int + 1;
        if below(words.last(), limit) && next > prior { next } else { prior }
    }
}

pub proof fn finite_sweep(words: Seq<u64>, limit: Option<u64>)
    ensures ({
        let k = representative(words, limit);
        &&& 0 <= k <= cutoff(limit)
        &&& cutoff(encode(k)) == k
        &&& (k == 0 || exists|i:int| 0 <= i < words.len() && (#[trigger] words[i]) as int + 1 == k)
        &&& forall|i:int| 0 <= i < words.len() ==> below(#[trigger] words[i], limit) == below(words[i], encode(k))
    }),
    decreases words.len(),
{
    if words.len() > 0 {
        let prior = words.drop_last();
        finite_sweep(prior, limit);
        let k = representative(words, limit);
        let old = representative(prior, limit);
        assert(words.last() == words[words.len() - 1]);
        if k != 0 && k == old {
            let j = choose|i:int| 0 <= i < prior.len() && (#[trigger] prior[i]) as int + 1 == old;
            assert(prior[j] == words[j]);
        }
        assert forall|i:int| 0 <= i < words.len() implies
            below(#[trigger] words[i], limit) == below(words[i], encode(k)) by {
            if i < prior.len() {
                assert(prior[i] == words[i]);
                assert(below(prior[i], limit) == below(prior[i], encode(old)));
            }
        }
    }
}

// Any score depending only on these predicate values is covered, including
// the maximum of normalized original weighted error bounds across a family.
pub proof fn minimum_over_all(words: Seq<u64>, loss: spec_fn(Option<u64>) -> real, best: Option<u64>)
    requires
        forall|a:Option<u64>, b:Option<u64>|
            (forall|i:int| 0 <= i < words.len() ==> below(#[trigger] words[i], a) == below(words[i], b))
                ==> #[trigger] loss(a) == #[trigger] loss(b),
        forall|candidate:Option<u64>|
            (cutoff(candidate) == 0 || exists|i:int| 0 <= i < words.len()
                && (#[trigger] words[i]) as int + 1 == cutoff(candidate))
            ==> loss(best) <= #[trigger] loss(candidate),
    ensures forall|limit:Option<u64>| loss(best) <= #[trigger] loss(limit),
{
    assert forall|limit:Option<u64>| loss(best) <= #[trigger] loss(limit) by {
        finite_sweep(words, limit);
        let candidate = encode(representative(words, limit));
        assert(loss(best) <= loss(candidate));
        assert(loss(candidate) == loss(limit));
    }
}

} // verus!
