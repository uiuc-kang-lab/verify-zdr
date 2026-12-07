verus! {
pub open spec fn ordinary_status(weights:Seq<f32>,shape:text::Shape,body:Seq<u8>,out:nat,seen:Seq<bool>)->gv::Verdict {
    if gv::clear_polls(seen) {
        predicted(weights,shape,body,out,gv::all_continue(CONTEXT as int,records::token_count(body) as usize),0).0
    }else{gv::Verdict::Cancelled}
}
pub open spec fn actual_status(c:Completion)->gv::Verdict {
    match c {
        Completion::Complete(n)=>gv::Verdict::Complete(n as nat),Completion::Cancelled=>gv::Verdict::Cancelled,
        Completion::Rejected=>gv::Verdict::Rejected,Completion::Failed=>gv::Verdict::Unavailable,
    }
}
}
