//! From a complete private input to the record offered for slot registration.
use crate::{checked_slot_decoder as worker, isolated_qwen as qwen, joined_slot_handoff::owner,
    prompt_admission};
#[cfg(not(shared_record))]
use crate::preloaded_request_proof as input;
#[cfg(shared_record)]
use confined_inference::canonical_record as input;
use confined_inference::{decoder::Decoder, native_float, qwen3, v3_prompt, v3_wire as wire};
use vstd::prelude::*;

verus! {
pub open spec fn user(record:Seq<u8>)->Seq<u8>
    recommends record.len()==65 && record[0]<=64,
{ record.subrange(1,1+record[0] as int) }

pub proof fn admitted(record:Seq<u8>, body:Seq<u8>)
    requires qwen::tables(),record.len()==65,record[0]<=64,vstd::utf8::valid_utf8(user(record)),
        input::encoded(body,input::input_model(record)),
    ensures input::input_model(record).is_ok(),qwen::request_for(user(record),body),
{
    let text=user(record);
    prompt_admission::bounded_prompt(text);
    let ids=v3_prompt::prepared_model(text).unwrap();
    let n=wire::word_at(body,4);
    let words=Seq::new(n as nat,|i:int| wire::word_at(body,8+4*i));
    assert(words =~= ids);
    assert forall|i:int| 0<=i<v3_prompt::PREFILL_SLOTS implies {
        let id=#[trigger] wire::word_at(body,8+4*i);
        id<qwen3::VOCAB && (i>=n ==> id==0)
    } by {
        if i<n {assert(ids[i]<qwen3::VOCAB);}
    }
}

pub open spec fn admitted_input(record:Seq<u8>)->bool
    recommends record.len()==65,
{ record[0]<=64 && vstd::utf8::valid_utf8(user(record)) }

pub fn evaluate<F:FnMut()->bool>(record:&[u8;65], decoder:&mut Decoder, logits:&mut [f32],
    cancelled:&mut F, Ghost(work):Ghost<Seq<owner::Step>>)->(out:([u8;wire::RESPONSE_BYTES],bool))
    requires qwen::tables(),native_float::native_model(),old(decoder).valid(),
        old(decoder).limit()>=v3_prompt::PREFILL_SLOTS+2,old(logits).len()==qwen3::VOCAB,
        forall|f:F| f.requires(()),
    ensures ({
        let weights=old(decoder).model_weights();
        &&& if admitted_input(record@) {
            let text=user(record@);
            &&& out.0@==qwen::evaluator(weights)(text,out.1)
            &&& forall|time:int| worker::worker_binding(work,weights,text,out.1) ==>
                #[trigger] worker::worker_binding(work.push(owner::Step::Candidate(time,out.0@)),weights,text,out.1)
        } else {
            wire::word_at(out.0@,0)==wire::ANSWER && wire::zero_reply(out.0@)
        }
    }),
{
    let ghost weights=decoder.model_weights();
    let mut body=[0u8;wire::REQUEST_BYTES];
    let tokenized=input::prepare(record,&mut body,&mut [0u8;136],&mut [0u32;v3_prompt::PREFILL_SLOTS]);
    proof {
        let text=input::canonical_user(record@);
        assert(vstd::utf8::valid_utf8(text) && text.len()<=64);
        prompt_admission::bounded_prompt(text);
        #[cfg(not(shared_record))]
        assert(tokenized);
        #[cfg(shared_record)]
        assert(tokenized==admitted_input(record@));
    }
    let mut response=[0u8;wire::RESPONSE_BYTES];
    let stop=wire::evaluate(decoder,logits,&body,&mut response,cancelled);
    proof {
        if admitted_input(record@) {
            admitted(record@,body@);
            worker::evaluated_registration(weights,user(record@),body@,response@,stop,work);
        } else {
            assert(input::input_model(record@).is_err());
            assert(body@[0]==0 && body@[1]==0 && body@[2]==0 && body@[3]==0);
            let (a,b,c,d)=(body@[0],body@[1],body@[2],body@[3]);
            assert((((a as u32)<<24)|((b as u32)<<16)|((c as u32)<<8)|(d as u32))==0u32)
                by(bit_vector) requires a==0,b==0,c==0,d==0;
            assert(wire::word_at(body@,0)==0u32);
        }
    }
    (response,stop)
}
}
