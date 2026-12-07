// Contract on the same ScheduledProducer that executes the model.
verus! {
pub open spec fn predicted(weights:Seq<f32>,shape:text::Shape,body:Seq<u8>,out:nat,
    plan:Seq<bool>,offset:nat)->gv::Decision{
    if !records::inference_request_valid(body,MAX_INPUT,MAX_NEW_TOKENS as u32)
        || !vstd::utf8::valid_utf8(body.skip(8)){(gv::Verdict::Rejected,offset)}
    else{text::text_decision(weights,None,body.skip(8),shape,CONTEXT as int,limits(),
        records::token_count(body) as usize,out,plan,offset)}
}
pub open spec fn returned(c:Completion,phase:Phase)->gv::Verdict{
    match c {Completion::Complete(n)=>gv::Verdict::Complete(n as nat),Completion::Cancelled=>
        if phase==Phase::Missing{gv::Verdict::Unavailable}else{gv::Verdict::Cancelled},
        _=>gv::Verdict::Rejected}
}
pub fn compare<S:NextPoll,T:NextPoll>(left:&mut ScheduledProducer<S>,right:&mut ScheduledProducer<T>,
    body:&[u8],a:&mut[u8],b:&mut[u8])->(results:(Completion,Completion))
    requires old(left).ready(),old(right).ready(),old(left).polls().valid(),old(right).polls().valid(),
        old(left).polls().state()==Phase::Active,old(right).polls().state()==Phase::Active,
        old(left).polls().plan().is_some(),old(left).polls().plan()==old(right).polls().plan(),
        old(left).polls().issued().len()==old(right).polls().issued().len(),
        old(left).weights()==old(right).weights(),old(left).shape()==old(right).shape(),old(a).len()==old(b).len(),
    ensures results.0==results.1,final(left).polls().state()==final(right).polls().state(),
        final(left).polls().issued().len()==final(right).polls().issued().len(),
        final(a)@==final(b)@,
        final(left).calls()==old(left).calls().push((body@,final(a)@,results.0)),
        final(right).calls()==old(right).calls().push((body@,final(b)@,results.1)),
{
    let x=left.invoke_scheduled(body,a);
    let y=right.invoke_scheduled(body,b);
    proof { match x {Completion::Complete(n)=>{successful_body_unique(old(left).weights(),old(left).shape(),body@,a@,n,b@,n);},
        _=>{assert(a@ =~= b@);}} }
    (x,y)
}
}
