// A sufficient all-continue tape exists for every reachable generic call.
verus! {
pub open spec fn all_continue(limit:int,maximum:usize)->Seq<bool> {
    Seq::new(2 + limit as nat + 2*(maximum as nat),|_:int| false)
}

pub proof fn continue_at(prompt:nat,limit:nat,maximum:usize,attempt:nat)
    requires attempt<poll_limit(prompt as int,limit as int,maximum as nat),
    ensures at(all_continue(limit as int,maximum),attempt)==Some(false),
{
    let n=vstd::math::min(limit as int-prompt as int,maximum as int);
    assert(n<=maximum);
}

pub open spec fn ordinary_generated(weights:Seq<f32>,prompt:Seq<u32>,limit:int,out:nat,logits:nat,
    maximum:usize,seen:Seq<bool>,result:Result<Completion,GenerationError>)->bool {
    if clear_polls(seen) {
        &&& generation_decision(weights,prompt,limit,out,logits,maximum,all_continue(limit,maximum),0)
            ==(generated_result(result,Phase::Active),seen.len())
        &&& !(result matches Ok(c) && c.stop_reason==StopReason::Cancelled)
    } else {
        result matches Ok(c) && c.stop_reason==StopReason::Cancelled && c.generated==0
    }
}
}
