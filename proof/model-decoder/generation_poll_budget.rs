// Appended to the pinned generic generation module by the source checker.
verus! {
pub open spec fn poll_limit(p:int, capacity:int, maximum:nat)->int {
    if p<=0 || p>capacity {0}
    else if p==capacity || maximum==0 {1}
    else { p + 2*vstd::math::min(capacity-p, maximum as int) }
}

pub open spec fn clear_polls(calls:Seq<bool>)->bool {
    forall|i:int| 0<=i<calls.len() ==> !#[trigger] calls[i]
}

pub open spec fn poll_result(calls:Seq<bool>, p:int, capacity:int, maximum:nat,
                             r:Result<Completion,GenerationError>)->bool {
    &&& calls.len()<=poll_limit(p,capacity,maximum)
    &&& match r {
        Ok(c) if c.stop_reason==StopReason::Cancelled =>
            calls.len()>0 && calls.last() && clear_polls(calls.drop_last()) && c.generated==0,
        Ok(c) => clear_polls(calls)
            && calls.len()==if c.generated==0 {1int} else {p+2*c.generated},
        Err(_) => clear_polls(calls),
    }
}

fn recorded_poll<F:FnMut()->bool>(callback:&mut F, calls:&mut Ghost<Seq<bool>>, bound:Ghost<int>)->(b:bool)
    requires forall|f:F| f.requires(()), clear_polls(old(calls)@), old(calls)@.len()<bound@,
    ensures final(calls)@==old(calls)@.push(b), clear_polls(final(calls)@)==!b,
        final(calls)@.drop_last()==old(calls)@, final(calls)@.last()==b,
{
    let b=callback();
    proof {
        *calls=Ghost(calls@.push(b));
        assert(calls@.drop_last() =~= old(calls)@);
        let last=old(calls)@.len() as int;
        assert(calls@[last]==b);
        if !b {
            assert forall|i:int| 0<=i<calls@.len() implies !#[trigger] calls@[i] by {
                if i<last {assert(calls@[i]==old(calls)@[i]);}
            }
        } else {
            assert(!clear_polls(calls@)) by {assert(calls@[last]);}
        }
    }
    b
}

pub proof fn production_poll_cap(p:int, capacity:int, maximum:nat)
    requires 0<=capacity<=2048, maximum<=256,
    ensures poll_limit(p,capacity,maximum)<=2304,
{
    if 0<p<capacity && maximum>0 {
        let steps=vstd::math::min(capacity-p,maximum as int);
        assert(p+steps<=capacity);
        assert(steps<=maximum);
    }
}
}
