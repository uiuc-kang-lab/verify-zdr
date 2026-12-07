verus! {
pub proof fn cut_text(weights:Seq<f32>,system:Option<Seq<u8>>,user:Seq<u8>,shape:Shape,limit:int,
    limits:Limits,maximum:usize,out:nat,p:Seq<bool>)
    ensures ({let b=text_decision(weights,system,user,shape,limit,limits,maximum,out,gv::all_continue(limit,maximum),0);
            b.0!=gv::Verdict::Unavailable && b.0!=gv::Verdict::Cancelled}),
        text_decision(weights,system,user,shape,limit,limits,maximum,out,p,0)
        ==gv::cut(p,0,text_decision(weights,system,user,shape,limit,limits,maximum,out,gv::all_continue(limit,maximum),0)),
{
    reveal(gv::first_stop);
    if let Ok(formatted)=tokenizer::format_model(system,user,shape.template) {
        if let Ok(q)=tokenizer::encode_model(formatted,shape.prompt,shape.scratch,shape.normalized) {
            gv::cut_generation(weights,q,limit,shape.generated,shape.logits,maximum,p);
        }
    }
}
}
