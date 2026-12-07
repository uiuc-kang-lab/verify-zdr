//! The selected response's length at the addressed source writer, before any private receipt.
#![cfg(verus_keep_ghost)]
use crate::budget::{decoded_length,table_bound};
use confined_boundary::{client,composition::Handler,effects,offer,records,Completion};
use confined_inference::{decoder,generation_verified as gv,text,tokenizer};
use confined_producer as producer;
use owned_application::{owned_records::Produced,response_cut_observer::Cut,selected_producer::Selected};
use vstd::prelude::*;

verus! {

/// A prior public configuration or observation must establish this relation to
/// the addressed authenticated request. Neither the token field nor any model
/// output is passed to the public policy by these proofs.
pub open spec fn within(request:Seq<u8>,upper:nat)->bool {
    let body=request.skip(9);
    records::inference_request_valid(body,producer::MAX_INPUT,producer::MAX_NEW_TOKENS as u32)
        ==> records::token_count(body)<=upper
}

proof fn emission(w:Seq<f32>,prompt:Seq<u32>,limit:int,max:usize,tape:Seq<bool>,i:nat,g:nat)
    requires g<=max,
    ensures gv::emit(w,prompt,limit,max,tape,i,g).0 matches gv::Verdict::Complete(n) ==> n<=max,
    decreases max as int-g,
{
    reveal(gv::emit);
    if g<max { emission(w,prompt,limit,max,tape,i+2,g+1); }
}

proof fn prefill(w:Seq<f32>,prompt:Seq<u32>,limit:int,max:usize,tape:Seq<bool>,i:nat,p:nat)
    ensures gv::prefill(w,prompt,limit,max,tape,i,p).0 matches gv::Verdict::Complete(n) ==> n<=max,
    decreases prompt.len() as int-p,
{
    reveal(gv::prefill);
    if p>=prompt.len(){emission(w,prompt,limit,max,tape,i,0);}
    else{prefill(w,prompt,limit,max,tape,i+1,p+1);}
}

pub proof fn rendered(w:Seq<f32>,shape:text::Shape,q:Seq<u8>,out:nat,seen:Seq<bool>,n:nat)
    -> (result:(Seq<u32>,nat,Seq<u8>))
    requires producer::ordinary_status(w,shape,q,out,seen)==gv::Verdict::Complete(n),
    ensures records::inference_request_valid(q,producer::MAX_INPUT,producer::MAX_NEW_TOKENS as u32),
        result.0.len()<=records::token_count(q), result.2.len()==n,
        tokenizer::decode_model(result.0,true,result.1)==Ok(result.2),
{
    let limit=producer::CONTEXT as int;
    let max=records::token_count(q) as usize;
    let tape=gv::all_continue(limit,max);
    let user=q.skip(8);
    let formatted=tokenizer::format_model(None,user,shape.template)->Ok_0;
    let prompt=tokenizer::encode_model(formatted,shape.prompt,shape.scratch,shape.normalized)->Ok_0;
    assert(producer::predicted(w,shape,q,out,tape,0).0==gv::Verdict::Complete(n));
    assert(text::text_decision(w,None,user,shape,limit,producer::limits(),max,out,tape,0).0==gv::Verdict::Complete(n));
    let result=gv::generation_decision(w,prompt,limit,shape.generated,shape.logits,max,tape,0);
    assert(result.0 is Complete);
    let count=result.0->Complete_0;
    prefill(w,prompt,limit,max,tape,1,0);
    assert(count<=max);
    gv::sequence_prefix(w,prompt,0,count);
    let tokens=gv::sequence(w,prompt,count);
    let cap=if out<producer::MAX_OUTPUT{out}else{producer::MAX_OUTPUT as nat};
    let value=tokenizer::decode_model(tokens,true,cap);
    assert(value matches Ok(bytes) && bytes.len()==n);
    (tokens,cap,value->Ok_0)
}

proof fn measured_length(w:Seq<f32>,shape:text::Shape,q:Seq<u8>,out:nat,seen:Seq<bool>,n:nat)
    requires table_bound(), producer::ordinary_status(w,shape,q,out,seen)==gv::Verdict::Complete(n),
    ensures records::inference_request_valid(q,producer::MAX_INPUT,producer::MAX_NEW_TOKENS as u32),
        n<=144*records::token_count(q),
{
    let (tokens,cap,body)=rendered(w,shape,q,out,seen,n);
    decoded_length(tokens,true,cap,body);
}

/// The stored record attests to an already executed invocation of the selected
/// producer. Its public contract includes that invocation's own cancellation tape.
pub proof fn selected_record<C:client::Primitives,F:FnMut()->bool>(
    p:Produced<Selected<'_,C,F>>,request:Seq<u8>,cap:u32,upper:nat,
)
    requires table_bound(),p.valid(request,cap),within(request,upper),
    ensures p.bytes().skip(10).len()<=144*upper,
        !(p.completion() is Complete) ==> p.bytes().len()==10,
{
    let h=p.before();let q=request.skip(9);let end=p.completion();
    assert(h.measured(q,p.output(),end,p.decisions()));
    if let Completion::Complete(n)=end {
        measured_length(decoder::bf16_weights(h.bytes()),h.shape(),q,p.output().len(),p.decisions(),n as nat);
    }
    assert(p.bytes().skip(10) =~= p.bytes().subrange(10,p.bytes().len() as int));
}

/// This observer reads only the nominated socket and the returned prefix. A
/// same-round private completion is unrestricted and can target another socket.
pub proof fn addressed_header<C:client::Primitives,X:client::Primitives,F:FnMut()->bool>(
    c:Cut<Selected<'_,X,F>>,upper:nat,
)
    requires table_bound(),c.valid::<C>(),c.initial_header(),
        within(c.work.unwrap().order().request(),upper),
    ensures ({
        let r=c.work.unwrap().response().unwrap();
        &&& r.produced().bytes().skip(10).len()<=144*upper
        &&& 26<=r.ciphertext().len()<=26+144*upper
        &&& upper<=1 && c.count==Some(3usize) ==> c.bytes==seq![0u8,0u8,0u8]
    }),
{
    let w=c.work.unwrap();let r=w.response().unwrap();let p=r.produced();
    assert(r.valid(w.order(),w.grant().unwrap()));
    selected_record(p,w.order().request(),w.order().ep().response,upper);
    if upper<=1 && c.count==Some(3usize) {
        c.header_bytes::<C>();
        let k=r.ciphertext().len() as u32;
        assert((k>>24) as u8==0 && (k>>16) as u8==0 && (k>>8) as u8==0)
            by(bit_vector) requires k<=170u32;
        let header=offer::word_bytes(k);
        assert(w.response_write().unwrap().wire()==effects::frame(r.ciphertext()));
        assert((header+r.ciphertext()).take(3) =~= seq![0u8,0u8,0u8]);
    }
}

/// The selected profile's ceiling holds even when the client never disclosed a budget.
pub proof fn stock_ceiling<C:client::Primitives,X:client::Primitives,F:FnMut()->bool>(
    c:Cut<Selected<'_,X,F>>,
)
    requires table_bound(), c.valid::<C>(), c.initial_header(),
    ensures ({
        let r=c.work.unwrap().response().unwrap();
        &&& r.produced().bytes().skip(10).len()<=36864
        &&& 26<=r.ciphertext().len()<=36890
    }),
{
    assert(within(c.work.unwrap().order().request(),256));
    addressed_header::<C,X,F>(c,256);
}

}
