verus! {
pub open spec fn ordinary_text(weights:Seq<f32>,system:Option<Seq<u8>>,user:Seq<u8>,shape:Shape,
    limit:int,limits:Limits,maximum:usize,out:nat,seen:Seq<bool>,result:Result<Completion,TextError>)->bool {
    if gv::clear_polls(seen) {
        text_decision(weights,system,user,shape,limit,limits,maximum,out,gv::all_continue(limit,maximum),0)
            ==(text_result(result,crate::scheduled_external_polls::Phase::Active),seen.len())
        && !(result matches Ok(c) && c.stop_reason==generation::StopReason::Cancelled)
    } else {
        result matches Ok(c) && c.stop_reason==generation::StopReason::Cancelled
    }
}
}
