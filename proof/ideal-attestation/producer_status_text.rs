// The bounded text pipeline's tokenizer and decoder determine the status before
// and after generation. Prior scratch bytes do not enter either decision.
verus! {
pub open spec fn text_decision(weights:Seq<f32>,system:Option<Seq<u8>>,user:Seq<u8>,shape:Shape,
    limit:int,limits:Limits,maximum:usize,output:nat,plan:Seq<bool>,i:nat)->gv::Decision {
    let reject=(gv::Verdict::Rejected,i);
    if user.len()+match system{Some(s)=>s.len(),None=>0}>limits.max_input_bytes {reject}
    else { match tokenizer::format_model(system,user,shape.template){
        Err(_)=>reject,Ok(formatted)=>if !vstd::utf8::valid_utf8(formatted){reject}else{
            match tokenizer::encode_model(formatted,shape.prompt,shape.scratch,shape.normalized){
                Err(_)=>reject,Ok(tokens)=>if tokens.len()>limits.max_prompt_tokens{reject}else{
                    let d=gv::generation_decision(weights,tokens,limit,shape.generated,shape.logits,maximum,plan,i);
                    match d.0{gv::Verdict::Complete(n)=>{
                        let capacity=if output<limits.max_output_bytes{output}else{limits.max_output_bytes as nat};
                        match tokenizer::decode_model(gv::sequence(weights,tokens,n),true,capacity){
                            Ok(bytes)=>(gv::Verdict::Complete(bytes.len()),d.1),Err(_)=>(gv::Verdict::Rejected,d.1),
                        }
                    },_=>d}
                }
            }
        }
    }}
}
pub open spec fn text_result(r:Result<Completion,TextError>,phase:Phase)->gv::Verdict {
    match r{Err(_)=>gv::Verdict::Rejected,Ok(c)=>if c.stop_reason==generation::StopReason::Cancelled {
        if phase==Phase::Missing{gv::Verdict::Unavailable}else{gv::Verdict::Cancelled}
    }else{gv::Verdict::Complete(c.bytes as nat)}}
}
}
