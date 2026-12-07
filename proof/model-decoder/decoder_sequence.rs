// Connect normally returned calls on one cache to the production token-history model.
use crate::decoder_cache::canonical_cache;
use crate::decoder_composition as cut;
use crate::generation_verified::replay;
use vstd::prelude::*;

verus! {

pub struct Call {
    pub headers: Seq<cut::Header>,
    pub attention: Seq<cut::AttentionReturn>,
    pub logits: Seq<f32>,
}

pub open spec fn raw_after(calls: Seq<Call>, count: int) -> Seq<u32> {
    if count == 0 { Seq::empty() } else { calls[count-1].headers[28].cache }
}

pub open spec fn call_at(w: Seq<f32>, tokens: Seq<u32>, calls: Seq<Call>, i: int) -> bool {
    let c = calls[i];
    tokens[i] < 151936 && c.headers.len() == 29 && c.attention.len() == 28
        && cut::initial(w, tokens[i] as int, raw_after(calls,i), i, c.headers[0])
        && (forall|l: int| 0 <= l < 28 ==> #[trigger] cut::step_cut(w,c.headers,c.attention,l,i))
        && cut::public_exit(w,c.headers[28],c.logits)
}

// On an empty prefix the physical cache is empty. Each succeeding call uses
// its predecessor's actual raw cache, including any noncanonical NaN payload.
pub proof fn prefix_replay(w: Seq<f32>, tokens: Seq<u32>, calls: Seq<Call>, count: nat)
    requires w.len() == 596049920, count <= tokens.len() <= 2048, calls.len() == tokens.len(),
        forall|i: int| 0 <= i < count ==> #[trigger] call_at(w,tokens,calls,i),
    ensures canonical_cache(raw_after(calls,count as int)) == replay(w,tokens.take(count as int)).cache,
        raw_after(calls,count as int).len() == count*57344,
        count > 0 ==> calls[count as int-1].logits == replay(w,tokens.take(count as int)).logits,
        count > 0 ==> calls[count as int-1].logits.len() == 151936,
        count > 0 ==> calls[count as int-1].headers[28].completed == count,
        count > 0 ==> calls[count as int-1].headers[28].pending == 0,
        forall|old: int, j: int| 0 <= old <= count && 0 <= j < raw_after(calls,old).len() ==>
            #[trigger] raw_after(calls,count as int)[j] == #[trigger] raw_after(calls,old)[j],
    decreases count,
{
    let prefix = tokens.take(count as int);
    if count == 0 {
        assert(canonical_cache(raw_after(calls,0)) =~= Seq::<u32>::empty());
        reveal_with_fuel(replay,1);
    } else {
        let i = count as int - 1;
        let c = calls[i];
        prefix_replay(w,tokens,calls,i as nat);
        assert(call_at(w,tokens,calls,i));
        cut::successful_decoder(w,tokens[i] as int,raw_after(calls,i),i,c.headers,c.attention,c.logits);
        assert(prefix.drop_last() =~= tokens.take(i));
        assert(prefix.last() == tokens[i]);
        reveal_with_fuel(replay,1);
        assert forall|old: int, j: int| 0 <= old <= count && 0 <= j < raw_after(calls,old).len() implies
            #[trigger] raw_after(calls,count as int)[j] == #[trigger] raw_after(calls,old)[j] by {
            if old < count {
                assert(raw_after(calls,old).len() <= raw_after(calls,i).len()) by {
                    if old > 0 {
                        prefix_replay(w,tokens,calls,old as nat);
                    }
                }
                assert(raw_after(calls,i)[j] == raw_after(calls,old)[j]);
            }
        }
    }
}

} // verus!
