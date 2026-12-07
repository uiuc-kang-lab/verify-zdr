// The same physical packet supplies both the user bytes and the generation budget.
// A trace records the native decoder calls, winning IDs, stores and rendering cuts.
use crate::{chat_input_pipeline as input, decoder::bf16_weights, decoder_sequence as ds,
    encoder_result_fold as enc, generation as g, generation_replay as gen,
    generation_verified as gv, greedy_text, text, text_decode_folds as render, tokenizer};
use vstd::prelude::*;

verus! {

pub open spec fn shape() -> text::Shape {
    text::Shape { template:32768, prompt:2048, generated:256,
        scratch:131072, normalized:131072, logits:151936 }
}

pub struct Trace {
    pub first:int, pub second:int, pub prompt:Seq<u32>, pub emitted:Seq<u32>,
    pub calls:Seq<ds::Call>, pub buffers:Seq<Seq<u32>>, pub tag:u8, pub count:usize,
    pub rendering:Seq<render::Prefix>,
}

pub open spec fn selected(model:Seq<u8>, budget:usize, t:Trace) -> bool {
    let w=bf16_weights(model);
    let n=t.count;
    &&& n==t.emitted.len() && n<=budget<=256
    &&& 0<t.prompt.len()<=2048 && n<=2048-t.prompt.len()
    &&& gen::output_stores(t.emitted,t.buffers,256)
    &&& if n==0 {
        t.prompt.len()==2048 && t.tag==2
    } else {
        &&& t.calls.len()==gen::history(t.prompt,t.emitted).len()
        &&& forall|i:int| 0<=i<t.calls.len() ==> #[trigger] ds::call_at(w,gen::history(t.prompt,t.emitted),t.calls,i)
        &&& forall|i:int| 0<=i<n ==> #[trigger] gen::decision(t.prompt,t.emitted,t.calls,i)
        &&& forall|i:int| 0<=i<n-1 ==> !gv::eos(#[trigger] t.emitted[i])
        &&& gv::eos(t.emitted.last()) || n==budget || n==2048-t.prompt.len()
        &&& t.tag==if gv::eos(t.emitted.last()) {0u8} else if n==budget {1} else {2}
    }
}

pub open spec fn captured(model:Seq<u8>, user:Seq<u8>, budget:usize, t:Trace, bytes:Seq<u8>, physical:nat) -> bool {
    let formatted=tokenizer::verified_format::format_bytes(None,user);
    &&& input::terminal(user,t.first) && t.first==user.len()
    &&& input::terminal(formatted,t.second)
    &&& enc::result(formatted,2048,131072,131072)==Some(Ok(t.prompt))
    &&& selected(model,budget,t)
    &&& t.rendering.len()==t.count+1
    &&& t.rendering[0]==Ok((Seq::<u8>::empty(),Seq::<u8>::empty()))
    &&& forall|i:int| 0<=i<t.count ==> #[trigger] t.rendering[i+1]==
        render::next_token(t.rendering[i],t.buffers.last()[i],physical)
    &&& render::finish_record(t.rendering.last(),physical)==Ok(bytes)
}

pub open spec fn input_rejected(user:Seq<u8>, index:int) -> bool {
    let formatted=tokenizer::verified_format::format_bytes(None,user);
    input::terminal(user,index) && (index<user.len() ||
        match enc::result(formatted,2048,131072,131072) { Some(Err(_)) => true, _ => false })
}

pub proof fn input_error_excludes_success(model:Seq<u8>,user:Seq<u8>,budget:usize,t:Trace,
    bytes:Seq<u8>,physical:nat,index:int)
    requires user.len()<=16384, input_rejected(user,index),
    ensures !captured(model,user,budget,t,bytes,physical),
{
    if captured(model,user,budget,t,bytes,physical) {
        input::classify(user,index);
        input::classify(user,t.first);
    }
}

pub open spec fn workspace(bytes:Seq<u8>,physical:nat) -> Seq<u8> {
    bytes+Seq::new((physical-bytes.len()) as nat, |i:int| 0u8)
}

pub open spec fn completion(t:Trace, bytes:Seq<u8>) -> text::Completion {
    text::Completion{bytes:bytes.len() as usize,tokens:t.count,stop_reason:gen::reason(t.tag)}
}

pub proof fn request_text(model:Seq<u8>,user:Seq<u8>,budget:usize,t:Trace,bytes:Seq<u8>,physical:nat)
    requires model.len()==1192099840, user.len()<=16384, 0<budget<=256, physical<=61440,
        captured(model,user,budget,t,bytes,physical),
    ensures ({
        let w=bf16_weights(model);
        &&& tokenizer::encode_model(tokenizer::verified_format::format_bytes(None,user),2048,131072,131072)==Ok(t.prompt)
        &&& t.emitted==gv::sequence(w,t.prompt,t.count as nat)
        &&& tokenizer::decode_model(t.emitted,true,physical)==Ok(bytes)
        &&& bytes.len()<=physical && workspace(bytes,physical).len()==physical && workspace(bytes,physical).take(bytes.len() as int)==bytes
        &&& completion(t,bytes).stop_reason!=g::StopReason::Cancelled
        &&& text::authorized(w,None,user,shape(),2048,text::Limits{max_input_bytes:16384,
            max_prompt_tokens:2048,max_output_bytes:61440},g::Options{max_new_tokens:budget},
            workspace(bytes,physical),completion(t,bytes))
    }),
{
    input::producer_encode_cut(user,t.first,t.second);
    enc::formatted_prompt(None,user);
    let w=bf16_weights(model);
    let c=g::Completion{generated:t.count,stop_reason:gen::reason(t.tag)};
    if t.count==0 {
        assert(t.emitted =~= Seq::<u32>::empty());
        assert(t.buffers.last() =~= gen::public_output(Seq::empty(),256));
        gen::empty_completion(w,t.prompt,budget,2048,256,false,t.tag);
    } else {
        gen::emitted_completion(w,t.prompt,t.emitted,t.calls,budget,2048,256,t.count,t.tag,t.buffers);
    }
    gen::stored_prefix(t.emitted,t.buffers,256,t.count as nat);
    assert(t.emitted.take(t.count as int) =~= t.emitted);
    assert(t.buffers.last().take(t.count as int) =~= t.emitted);
    assert forall|i:int| 0<=i<t.count implies #[trigger] t.rendering[i+1]==
        render::next_token(t.rendering[i],t.emitted[i],physical) by {}
    render::token_trace(t.emitted,physical,t.rendering,t.count as nat);
    match t.rendering.last() { Ok((_,_)) => {}, Err(_) => {} }
    greedy_text::greedy_bytes(w,t.prompt,budget,2048,t.buffers.last(),c,physical,61440,t.rendering);
    assert(workspace(bytes,physical).take(bytes.len() as int) =~= bytes);
    assert forall|i:int| bytes.len()<=i<physical implies #[trigger] workspace(bytes,physical)[i]==0 by {}
    assert(text::pipeline(w,None,user,shape(),2048,text::Limits{max_input_bytes:16384,
        max_prompt_tokens:2048,max_output_bytes:61440},g::Options{max_new_tokens:budget},
        workspace(bytes,physical),completion(t,bytes),tokenizer::verified_format::format_bytes(None,user),
        t.prompt,t.buffers.last()));
}

}
