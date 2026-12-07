// Join the observed model and tokenizer cuts with the producer's public relation.
use crate::{permitted_response, limits};
use confined_boundary::{Completion, records};
use confined_inference::{application_text as a, decoder::bf16_weights, generation_verified as gv, tokenizer};
use vstd::prelude::*;

verus! {
pub open spec fn wire(packet: Seq<u8>, status:u8, body:Seq<u8>) -> Seq<u8> {
    seq![2u8]+packet.subrange(1,9)+seq![status]+body
}

pub proof fn request_record(model:Seq<u8>,packet:Seq<u8>,t:a::Trace,bytes:Seq<u8>,physical:usize)
    requires ({
        let request=packet.skip(9);
        &&& records::request_valid(packet,61440)
        &&& records::inference_request_valid(request,16384,256)
        &&& model.len()==1192099840 && physical<=61440
        &&& a::captured(model,packet.skip(17),records::token_count(request) as usize,t,bytes,physical as nat)
    }),
    ensures ({
        let w=bf16_weights(model);
        let response=wire(packet,0,bytes);
        &&& permitted_response(w,a::shape(),packet,a::workspace(bytes,physical as nat),
            Completion::Complete(bytes.len() as usize),response,physical)
        &&& response.subrange(1,9)==packet.subrange(1,9)
        &&& a::workspace(bytes,physical as nat).len()==physical
        &&& response.skip(10)==bytes
        &&& tokenizer::decode_model(gv::sequence(w,t.prompt,t.count as nat),true,physical as nat)
                ==Ok(response.skip(10))
        &&& tokenizer::encode_model(tokenizer::verified_format::format_bytes(None,packet.skip(17)),
                2048,131072,131072)==Ok(t.prompt)
    }),
{
    let request=packet.skip(9);
    let user=packet.skip(17);
    let budget=records::token_count(request) as usize;
    assert(request.subrange(8,request.len() as int) =~= user);
    a::request_text(model,user,budget,t,bytes,physical as nat);
    let c=a::completion(t,bytes);
    assert(confined_inference::text::authorized(bf16_weights(model),None,user,a::shape(),2048,
        limits(),confined_inference::generation::Options{max_new_tokens:budget},a::workspace(bytes,physical as nat),c));
    let record=wire(packet,0,bytes);
    assert(record.subrange(1,9) =~= packet.subrange(1,9));
    assert(record.skip(10) =~= bytes);
    assert forall|i:int| 0<=i<8 implies #[trigger] record[i+1]==packet.subrange(1,9)[i] by {}
}

// Different concrete decoder caches, selector traces, and token append states
// may witness each run; a successful record under the same public inputs is unique.
pub proof fn successful_record_unique(model:Seq<u8>,packet:Seq<u8>,physical:usize,
    left:a::Trace,right:a::Trace,l:Seq<u8>,r:Seq<u8>)
    requires ({
        let request=packet.skip(9);
        let budget=records::token_count(request) as usize;
        &&& records::request_valid(packet,61440) && records::inference_request_valid(request,16384,256)
        &&& model.len()==1192099840 && physical<=61440
        &&& a::captured(model,packet.skip(17),budget,left,l,physical as nat)
        &&& a::captured(model,packet.skip(17),budget,right,r,physical as nat)
    }),
    ensures l==r, wire(packet,0,l)==wire(packet,0,r),
{
    request_record(model,packet,left,l,physical);
    request_record(model,packet,right,r,physical);
    crate::response_independent_of_history(bf16_weights(model),a::shape(),packet,
        a::workspace(l,physical as nat),Completion::Complete(l.len() as usize),wire(packet,0,l),
        a::workspace(r,physical as nat),Completion::Complete(r.len() as usize),wire(packet,0,r),physical);
}

pub proof fn bodyless_record(model:Seq<u8>,packet:Seq<u8>,completion:Completion,physical:usize)
    requires records::request_valid(packet,61440), physical<=61440,
        matches!(completion,Completion::Rejected | Completion::Cancelled | Completion::Failed),
    ensures ({
        let status=match completion {Completion::Rejected=>1u8, Completion::Cancelled=>2u8,_=>3u8};
        let response=wire(packet,status,Seq::empty());
        &&& response.len()==10 && response.subrange(1,9)==packet.subrange(1,9)
        &&& permitted_response(bf16_weights(model),a::shape(),packet,a::workspace(Seq::empty(),physical as nat),
            completion,response,physical)
    }),
{
    let status=match completion {Completion::Rejected=>1u8,Completion::Cancelled=>2u8,_=>3u8};
    let response=wire(packet,status,Seq::empty());
    assert(response.skip(10) =~= Seq::<u8>::empty());
    assert(response.subrange(1,9) =~= packet.subrange(1,9));
    assert forall|i:int| 0<=i<8 implies #[trigger] response[i+1]==packet.subrange(1,9)[i] by {}
    assert forall|i:int| 0<=i<physical implies #[trigger] a::workspace(Seq::empty(),physical as nat)[i]==0 by {}
}

// An invalid application envelope, invalid user UTF-8, or a returned encoder
// error precludes the success trace and is encoded under the original request ID.
pub proof fn rejected_input(model:Seq<u8>,packet:Seq<u8>,physical:usize,index:int,
    t:a::Trace,bytes:Seq<u8>)
    requires records::request_valid(packet,61440), physical<=61440,
        !records::inference_request_valid(packet.skip(9),16384,256) ||
            a::input_rejected(packet.skip(17),index),
    ensures !({
            let request=packet.skip(9);
            records::inference_request_valid(request,16384,256) &&
                a::captured(model,packet.skip(17),records::token_count(request) as usize,t,bytes,physical as nat)
        }),
        permitted_response(bf16_weights(model),a::shape(),packet,a::workspace(Seq::empty(),physical as nat),
            Completion::Rejected,wire(packet,1,Seq::empty()),physical),
{
    bodyless_record(model,packet,Completion::Rejected,physical);
    if records::inference_request_valid(packet.skip(9),16384,256) {
        a::input_error_excludes_success(model,packet.skip(17),records::token_count(packet.skip(9)) as usize,
            t,bytes,physical as nat,index);
    }
}

// The successful loader/offer and the request trace use one byte sequence.
// A digest equality alone supplies no equality to another proposed model.
pub proof fn approved_request_record<L:confined_boundary::artifact_loader::Primitives,
    P:confined_boundary::client::Primitives>(model:Seq<u8>,packet:Seq<u8>,physical:usize,
    t:a::Trace,bytes:Seq<u8>,offer:Seq<u8>,policy:confined_boundary::policy::Policy,
    challenge:&[u8;32],approval:confined_boundary::client::Approval)
    requires confined_boundary::client::approval_matches::<P>(policy,offer,challenge,approval),
        offer.subrange(68,100)==L::hash_model(model)@,
        records::request_valid(packet,61440), records::inference_request_valid(packet.skip(9),16384,256),
        model.len()==1192099840, physical<=61440,
        a::captured(model,packet.skip(17),records::token_count(packet.skip(9)) as usize,t,bytes,physical as nat),
    ensures L::hash_model(model)==policy.deployment@[1],
        L::hash_model(model)==approval.deployment@[1],
        permitted_response(bf16_weights(model),a::shape(),packet,a::workspace(bytes,physical as nat),
            Completion::Complete(bytes.len() as usize),wire(packet,0,bytes),physical),
{
    crate::startup::approved_model::<L,P>(model,offer,policy,challenge,approval);
    request_record(model,packet,t,bytes,physical);
}
}
