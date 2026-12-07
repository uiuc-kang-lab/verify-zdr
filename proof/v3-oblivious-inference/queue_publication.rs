//! Move a protected bounded Qwen result into the inherited receipt queue.
use crate::{addressed::{self,Address}, addressed_delivery as delivery, experiment as e, joint};
use confined_inference::{decoder::Decoder,native_float,tokenizer,qwen3,v3_prompt,v3_wire as wire};
use vstd::prelude::*;

pub use crate::sealed_reader::{tokens,text,client_text};

verus! {

// Empty text remains an observable successful return. Token IDs accepted
// by the model's padded output dimension can exceed the tokenizer table.
pub proof fn private_reader_outcomes(response:Seq<u8>)
    requires wire::decodable_reply(response),
    ensures wire::word_at(response,4)==1 ==> text(response)==Some(Seq::empty()),
        wire::word_at(response,8)>=tokenizer::VOCABULARY ==> text(response).is_none(),
{
    let ids=tokens(response);
    let n=wire::word_at(response,4);
    let first=wire::word_at(response,8);
    assert(ids.len()==n && ids[0]==first);
    reveal_with_fuel(tokenizer::verified_decode::text_prefix,3);
    if first>=tokenizer::VOCABULARY {
        tokenizer::verified_decode::text_error_tail(ids,true,1024,1,tokenizer::TokenizerError::InvalidToken);
    }
}

// Public scheduling and release carry no length or completion notification.
// The publication outcome and the rendered bytes belong to the functionality.
pub open spec fn submission(owner:Address) ->
    joint::World<e::State<()>,(bool,()),(),Seq<u8>,Address>
{
    joint::ideal(
        |_:e::Saved,a:Address,_:()| a==owner,
        |f:e::Protected<()>,response:Seq<u8>,a:Address,enabled:bool,published:bool| {
            let k=addressed::key(a);
            if enabled && published && !f.used.contains(k) {
                let pending=match text(response) {
                    Some(bytes)=>f.awaiting_receipt.insert(k,e::Parked{owner:k,record:bytes}),
                    None=>f.awaiting_receipt,
                };
                (e::Protected{used:f.used.insert(k),awaiting_receipt:pending,..f},
                 (),Seq::empty())
            } else { (f,(),Seq::empty()) }
        },
        |m:e::Saved,_:Address,_:bool,_:(),_:()| (m,()),
    )
}

// Even different private records, lengths, owners' prior states or
// publication outcomes cannot affect this activation's simulator view.
pub proof fn hidden_submission(owner:Address,a:Address,x:e::State<()>,y:e::State<()>,
    left:Seq<u8>,right:Seq<u8>,ok_left:bool,ok_right:bool)
    requires x.1==y.1,
    ensures ({
        let world=submission(owner);
        let l=world(x,left,a,(ok_left,())); let r=world(y,right,a,(ok_right,()));
        &&& l.0.1==r.0.1 && l.1==r.1 && l.2==r.2 && l.2.len()==0
    }),
{}

// Invoke the same evaluator used in the borrowed-records producer. Only
// the protected caller receives the output array and cancellation result.
pub fn evaluate<F:FnMut()->bool>(decoder:&mut Decoder,logits:&mut [f32],
    request:&[u8;wire::REQUEST_BYTES],cancelled:&mut F) -> (out:([u8;wire::RESPONSE_BYTES],bool))
    requires native_float::native_model(),old(decoder).valid(),
        old(decoder).limit()>=v3_prompt::PREFILL_SLOTS+2,old(logits).len()==qwen3::VOCAB,
        forall|f:F| f.requires(()),
    ensures wire::genuine(old(decoder).model_weights(),request@,out.0@,out.1),
        final(decoder).valid(),final(decoder).model_weights()==old(decoder).model_weights(),
        final(decoder).position()==0 && final(decoder).written().len()==0,
{
    let mut response=[0u8;wire::RESPONSE_BYTES];
    let stopped=wire::evaluate(decoder,logits,request,&mut response,cancelled);
    (response,stopped)
}

proof fn unpack(a:u8,b:u8,c:u8,d:u8,x:u8,y:u8,z:u8,w:u8)
    requires (((a as u32)<<24)|((b as u32)<<16)|((c as u32)<<8)|d as u32)
        == (((x as u32)<<24)|((y as u32)<<16)|((z as u32)<<8)|w as u32),
    ensures a==x && b==y && c==z && d==w,
{ assert(a==x && b==y && c==z && d==w) by(bit_vector)
    requires (((a as u32)<<24)|((b as u32)<<16)|((c as u32)<<8)|d as u32)
        == (((x as u32)<<24)|((y as u32)<<16)|((z as u32)<<8)|w as u32); }

pub proof fn canonical(weights:Seq<f32>,request:Seq<u8>,left:Seq<u8>,right:Seq<u8>,stop:bool)
    requires wire::genuine(weights,request,left,stop),wire::genuine(weights,request,right,stop),
    ensures left==right,
{
    assert forall|i:int| 0<=i<left.len() implies left[i]==right[i] by {
        let k=4*(i/4);
        assert(k==0 || k==4 || k==8 || k==12);
        assert(wire::word_at(left,k)==wire::word_at(right,k));
        unpack(left[k],left[k+1],left[k+2],left[k+3],right[k],right[k+1],right[k+2],right[k+3]);
    }
    assert(left =~= right);
}

// The two protected outputs may be produced independently. Equality of
// all four words follows from the existing semantic decoder contract.
pub proof fn common_publication(owner:Address,s:e::State<()>,weights:Seq<f32>,
    request:Seq<u8>,left:Seq<u8>,right:Seq<u8>,stop:bool,published:bool)
    requires e::coherent(s),!s.0.used.contains(addressed::key(owner)),
        wire::genuine(weights,request,left,stop),wire::genuine(weights,request,right,stop),
    ensures ({
        let world=submission(owner);
        let l=world(s,left,owner,(published,()));let r=world(s,right,owner,(published,()));
        let k=addressed::key(owner);
        &&& l==r && l.1==() && l.2.len()==0 && l.0.1==s.1 && e::coherent(l.0)
        &&& !published ==> l.0==s
        &&& published ==> l.0.0.used.contains(k) && world(l.0,right,owner,(true,())).0==l.0
        &&& published && text(left).is_none() ==> l.0.0.awaiting_receipt==s.0.awaiting_receipt
        &&& published && text(left).is_some() ==> l.0.0.awaiting_receipt==s.0.awaiting_receipt.insert(k,e::Parked{owner:k,record:text(left).unwrap()})

            && addressed::poll(l.0,owner,true).2==seq![addressed::reply(owner,text(right).unwrap())]
    }),
{ canonical(weights,request,left,right,stop); }

pub proof fn submission_through_delivery(owner:Address,s:e::State<()>,weights:Seq<f32>,
    request:Seq<u8>,left:Seq<u8>,right:Seq<u8>,stop:bool,b:nat,
    cmd:delivery::Command,t:delivery::Truth,d:delivery::Writer) -> (ticket:nat)
    requires e::coherent(s),!s.0.used.contains(addressed::key(owner)),
        wire::genuine(weights,request,left,stop),wire::genuine(weights,request,right,stop),
        ({
            let q=submission(owner)(s,left,owner,(true,())).0;
            &&& crate::receipt_delivery::ordered(delivery::stages(owner,q,seq![],b,cmd,t))
            &&& delivery::ready(owner,q,seq![],b,cmd,t,d)
        }),
    ensures ticket<=b, ({
        let publish=submission(owner);
        let l=publish(s,left,owner,(true,())).0;let r=publish(s,right,owner,(true,())).0;
        delivery::run(owner,None,(l,0),seq![],b,cmd,t,d)==
            delivery::run(owner,Some((0,ticket)),(r,0),seq![],b,cmd,t,d)
    }),
{
    common_publication(owner,s,weights,request,left,right,stop,true);
    delivery::private_only_ticket(owner,submission(owner)(s,left,owner,(true,())).0,b,cmd,t,d)
}

// Independent cancellation and publication choices affect presence. Two
// actual private text entries for this request must still contain equal bytes.
pub proof fn independent_entries(owner:Address,s:e::State<()>,weights:Seq<f32>,request:Seq<u8>,
    left:Seq<u8>,right:Seq<u8>,stop_l:bool,stop_r:bool,pub_l:bool,pub_r:bool)
    requires e::coherent(s),!s.0.used.contains(addressed::key(owner)),
        wire::genuine(weights,request,left,stop_l),wire::genuine(weights,request,right,stop_r),
    ensures ({
        let l=crate::delivery_window::record(submission(owner)(s,left,owner,(pub_l,())).0,owner);
        let r=crate::delivery_window::record(submission(owner)(s,right,owner,(pub_r,())).0,owner);
        &&& l==(if pub_l {text(left)} else {None})
        &&& r==(if pub_r {text(right)} else {None})
        &&& l.is_some() && r.is_some() ==> l==r
    }),
{
    let k=addressed::key(owner);
    assert(!s.0.awaiting_receipt.contains_key(k));
    if stop_l {assert(text(left).is_none());}
    if stop_r {assert(text(right).is_none());}
    if !stop_l && !stop_r {canonical(weights,request,left,right,false);}
}
}

use crate::{reader_tail as reader,staged_output as staged,write_skew as skew};

verus! {
pub open spec fn recipient(owner:Address,q:e::State<()>,reply:Seq<u8>,sink:reader::Reader)->staged::Output {
    staged::Output{queue:submission(owner)(q,reply,owner,(true,())).0,reader:sink,held:None,sent:false}
}

// Start from two separately evaluated genuine records, with unrelated
// prior protected states. The caller need not posit matching staged bytes.
pub proof fn published_staged_histories<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,
    weights:Seq<f32>,request:Seq<u8>,lr:Seq<u8>,rr:Seq<u8>,lq:e::State<()>,rq:e::State<()>,
    ls:S,rs:R,lp:reader::Reader,rp:reader::Reader,left:staged::Backend<S,A,C,P>,
    right:staged::Backend<R,A,T,P>,env:joint::Env<P,skew::Probe>,host:joint::Host<P,A>,
    h:joint::History<P>,lc:Seq<(C,bool)>,rc:Seq<(T,bool)>)
    requires e::coherent(lq),e::coherent(rq),!lq.0.used.contains(addressed::key(owner)),
        !rq.0.used.contains(addressed::key(owner)),wire::genuine(weights,request,lr,false),
        wire::genuine(weights,request,rr,false),text(lr).is_some(),
        reader::valid(lp,page,slots),reader::valid(rp,page,slots),slots>0,
        !lp.closed && !rp.closed,lp.data==rp.data,text(lr).unwrap().len()<page,
        lp.data.len()+text(lr).unwrap().len()<=i32::MAX,lc.len()==rc.len(),
    ensures ({
        let s=(ls,recipient(owner,lq,lr,lp));let r=(rs,recipient(owner,rq,rr,rp));
        let a=joint::run(staged::world(owner,page,slots,left),env,host,s,h,lc);
        let b=joint::run(staged::world(owner,page,slots,right),env,host,r,h,rc);
        &&& text(lr)==text(rr)
        &&& a!=b ==> staged::first(owner,page,slots,left,right,env,host,s,r,h,lc,rc).is_some()
    }),
{
    canonical(weights,request,lr,rr,false);
    common_publication(owner,lq,weights,request,lr,rr,false,true);
    common_publication(owner,rq,weights,request,lr,rr,false,true);
    let l=recipient(owner,lq,lr,lp);let r=recipient(owner,rq,rr,rp);
    staged::joint(owner,page,slots,left,right,env,host,(ls,l),(rs,r),text(lr).unwrap(),h,lc,rc);
}
}

use crate::terminal_output as terminal;

verus! {
// Final disposition is protected. A failed client cannot forward staged
// bytes even if the guest already published its result. The done tape
// still determines when the trusted launcher learns child completion.
pub open spec fn disposition(owner:Address,s:e::State<()>,reply:Seq<u8>,published:bool,
    successful:bool,sink:reader::Reader)->terminal::State {
    let q=submission(owner)(s,reply,owner,(published,())).0;
    if successful && q.0.awaiting_receipt.contains_key(addressed::key(owner)) {
        terminal::State::Answer(staged::Output{queue:q,reader:sink,held:None,sent:false})
    } else {terminal::State::Absent{pipe:sink,finished:false,passed:false}}
}

pub open spec fn released(reply:Seq<u8>,published:bool,successful:bool)->Option<Seq<u8>> {
    if published && successful {text(reply)} else {None}
}

pub proof fn terminal_publication(owner:Address,s:e::State<()>,weights:Seq<f32>,request:Seq<u8>,
    reply:Seq<u8>,stop:bool,published:bool,successful:bool,sink:reader::Reader,page:nat,slots:nat)
    requires e::coherent(s),!s.0.used.contains(addressed::key(owner)),wire::genuine(weights,request,reply,stop),
        reader::valid(sink,page,slots),!sink.closed,slots>0,
        released(reply,published,successful).is_some() ==> ({
            let n=released(reply,published,successful).unwrap().len();
            n<page && sink.data.len()+n<=i32::MAX
        }),
    ensures ({
        let state=disposition(owner,s,reply,published,successful,sink);
        let m=released(reply,published,successful);
        &&& terminal::valid(owner,state,m,page,slots)
        &&& terminal::pipe(state)==sink && (state is Absent)==m.is_none()
        &&& stop ==> m.is_none()
    }),
{
    independent_entries(owner,s,weights,request,reply,reply,stop,stop,published,published);
}

pub proof fn terminal_histories<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,weights:Seq<f32>,
    request:Seq<u8>,lr:Seq<u8>,rr:Seq<u8>,lq:e::State<()>,rq:e::State<()>,ls:S,rs:R,
    lp:reader::Reader,rp:reader::Reader,stop_l:bool,stop_r:bool,lpub:bool,rpub:bool,lok:bool,rok:bool,
    left:staged::Backend<S,A,C,P>,right:staged::Backend<R,A,T,P>,env:joint::Env<P,skew::Probe>,
    host:joint::Host<P,A>,h:joint::History<P>,lc:Seq<(C,bool)>,rc:Seq<(T,bool)>)
    requires e::coherent(lq),e::coherent(rq),!lq.0.used.contains(addressed::key(owner)),
        !rq.0.used.contains(addressed::key(owner)),wire::genuine(weights,request,lr,stop_l),
        wire::genuine(weights,request,rr,stop_r),reader::valid(lp,page,slots),reader::valid(rp,page,slots),
        !lp.closed && !rp.closed,slots>0,lp.data==rp.data,lc.len()==rc.len(),
        released(lr,lpub,lok).is_some() ==> ({
            let n=released(lr,lpub,lok).unwrap().len();n<page && lp.data.len()+n<=i32::MAX
        }),
        released(rr,rpub,rok).is_some() ==> ({
            let n=released(rr,rpub,rok).unwrap().len();n<page && rp.data.len()+n<=i32::MAX
        }),
    ensures ({
        let l=(ls,disposition(owner,lq,lr,lpub,lok,lp));let r=(rs,disposition(owner,rq,rr,rpub,rok,rp));
        let lm=released(lr,lpub,lok);let rm=released(rr,rpub,rok);
        let a=joint::run(terminal::world(owner,page,slots,left),env,host,l,h,lc);
        let b=joint::run(terminal::world(owner,page,slots,right),env,host,r,h,rc);
        let hit=terminal::first(owner,page,slots,left,right,env,host,l,r,h,lc,rc);
        &&& lm.is_some() && rm.is_some() ==> lm==rm
        &&& a!=b ==> hit.is_some()
        &&& lm.unwrap_or(seq![]).len()==0 && rm.unwrap_or(seq![]).len()==0 ==> (a!=b)==hit.is_some()
    }),
{
    terminal_publication(owner,lq,weights,request,lr,stop_l,lpub,lok,lp,page,slots);
    terminal_publication(owner,rq,weights,request,rr,stop_r,rpub,rok,rp,page,slots);
    if !stop_l && !stop_r {canonical(weights,request,lr,rr,false);}
    let l=(ls,disposition(owner,lq,lr,lpub,lok,lp));let r=(rs,disposition(owner,rq,rr,rpub,rok,rp));
    terminal::joint(owner,page,slots,left,right,env,host,l,r,released(lr,lpub,lok),
        released(rr,rpub,rok),h,lc,rc);
    let lm=released(lr,lpub,lok);let rm=released(rr,rpub,rok);
    let hit=terminal::first(owner,page,slots,left,right,env,host,l,r,h,lc,rc);
    assert(lm.is_some() && rm.is_some() ==> lm==rm);
    if lm.unwrap_or(seq![]).len()==0 && rm.unwrap_or(seq![]).len()==0 {
        assert(lm.is_none() || lm.unwrap().len()==0);
        assert(rm.is_none() || rm.unwrap().len()==0);
        assert(hit!=Some(staged::Cause::Admission));
        assert(hit.is_some() ==> hit==Some(staged::Cause::Public) || hit==Some(staged::Cause::Closure))
            by {if let Some(c)=hit {match c {staged::Cause::Admission=>{},_=>{}}}}
    }

}
}

use confined_inference::{generation::{Completion,GenerationError,StopReason},generation_verified as greedy,v3_decode};

verus! {
// Record construction used by the ordinary private Qwen reference. The
// service instead runs its fixed-round evaluator. Compare the exact bytes
// for every successful uncancelled ordinary completion on this request.
pub fn ordinary_record(ids:[u32;2],completion:Completion,Ghost(weights):Ghost<Seq<f32>>,
    Ghost(request):Ghost<Seq<u8>>,Ghost(capacity):Ghost<int>)
    -> (record:[u8;wire::RESPONSE_BYTES])
    requires wire::valid_request(request),
        completion.stop_reason!=StopReason::Cancelled,
        ({
            let used=wire::word_at(request,4);
            let prompt=Seq::new(used as nat,|i:int| wire::word_at(request,8+4*i));
            &&& capacity>=used as int+2
            &&& greedy::checked_choices(weights,prompt,completion.generated as nat)
            &&& greedy::authorized(weights,prompt,2,capacity,ids@,completion)
        }),
    ensures wire::genuine(weights,request,record@,false),
{
    let ghost used=wire::word_at(request,4);
    let ghost prompt=Seq::new(used as nat,|i:int| wire::word_at(request,8+4*i));
    let ghost a=greedy::choice(greedy::replay(weights,prompt).logits) as u32;
    proof {
        reveal_with_fuel(greedy::sequence,3);
        assert(prompt+Seq::empty() =~= prompt);
        assert(prompt+seq![a] =~= prompt.push(a));
        assert(greedy::sequence(weights,prompt,1) =~= seq![a]);
        assert(greedy::sequence(weights,prompt,2) =~= seq![a,greedy::choice(greedy::replay(weights,prompt.push(a)).logits) as u32]);
        assert(1<=completion.generated<=2);
        assert(ids@.take(completion.generated as int)[0]==ids@[0]);
        assert(greedy::finite_choice(weights,prompt,0));
        assert(v3_decode::all_finite(greedy::replay(weights,prompt).logits));
        if completion.generated==2 {
            assert(ids@.take(2)[1]==ids@[1]);
            assert(!greedy::eos(ids@[0]));
            assert(greedy::finite_choice(weights,prompt,1));
            assert(v3_decode::all_finite(greedy::replay(weights,prompt.push(a)).logits));
        }
    }
    let mut record=[0u8;wire::RESPONSE_BYTES];
    wire::encode_reply(&v3_decode::Reply{first:ids[0],second:ids[1],count:completion.generated as u32,valid:true},true,&mut record);
    record
}
}

verus! {
// A numerical failure on a reached token choice is a genuine padded
// failure in the service, including when it happens on the second choice.
pub fn numerical_record(Ghost(weights):Ghost<Seq<f32>>,Ghost(request):Ghost<Seq<u8>>) -> (record:[u8;wire::RESPONSE_BYTES])
    requires wire::valid_request(request),
        greedy::numerical_failure(weights,Seq::new(wire::word_at(request,4) as nat,
            |i:int| wire::word_at(request,8+4*i)),2),
    ensures wire::genuine(weights,request,record@,false),wire::zero_reply(record@),
{
    let ghost prompt=Seq::new(wire::word_at(request,4) as nat,|i:int| wire::word_at(request,8+4*i));
    proof {
        let i=choose|i:nat| i<2 && #[trigger] greedy::bad_choice(weights,prompt,i);
        let a=greedy::choice(greedy::replay(weights,prompt).logits) as u32;
        reveal_with_fuel(greedy::sequence,2);
        assert(prompt+Seq::empty() =~= prompt);
        assert(greedy::sequence(weights,prompt,1) =~= seq![a]);
        assert(prompt+seq![a] =~= prompt.push(a));
        if i==1 {
            assert(!greedy::eos(greedy::sequence(weights,prompt,1)[0]));
            assert(!v3_decode::all_finite(greedy::replay(weights,prompt.push(a)).logits));
        } else {
            assert(!v3_decode::all_finite(greedy::replay(weights,prompt).logits));
        }
    }
    let mut record=[0u8;wire::RESPONSE_BYTES];
    wire::encode_reply(&v3_decode::Reply{first:0,second:0,count:0,valid:false},false,&mut record);
    record
}

// Keep the ordinary outcome in the specification so that dropping every
// result, including a numerical failure, cannot satisfy the contract.
pub fn ordinary_generation<F:FnMut()->bool>(decoder:&mut Decoder,prompt:&[u32],logits:&mut [f32],cancelled:F,
    Ghost(request):Ghost<Seq<u8>>)
    -> (result:(Result<Completion,GenerationError>,[u8;wire::RESPONSE_BYTES]))
    requires native_float::native_model(),old(decoder).valid(),
        old(decoder).limit()>=prompt.len()+2,old(logits).len()==qwen3::VOCAB,forall|f:F| f.requires(()),
        wire::valid_request(request),
        prompt@==Seq::new(wire::word_at(request,4) as nat,|i:int| wire::word_at(request,8+4*i)),
    ensures ({
        let stopped=match result.0 {Ok(c)=>c.stop_reason==StopReason::Cancelled,Err(_)=>false};
        &&& wire::genuine(old(decoder).model_weights(),request,result.1@,stopped)
        &&& result.0 matches Err(e) ==> e==GenerationError::NonFiniteLogit && wire::zero_reply(result.1@)
        &&& stopped ==> wire::zero_reply(result.1@)
    }),
{
    let ghost weights=decoder.model_weights();
    let ghost capacity=decoder.limit();
    let mut ids=[0u32;2];
    proof {
        assert forall|j:int| 0<=j<prompt.len() implies #[trigger] prompt@[j]<qwen3::VOCAB by {
            assert(prompt@[j]==wire::word_at(request,8+4*j));
        }
        assert(greedy::valid_buffers(prompt@,capacity,2,2,logits.len() as nat));
    }
    let options=confined_inference::generation::Options{max_new_tokens:2};
    let c=confined_inference::generation::generate_checked(decoder,prompt,&mut ids,logits,options,cancelled);
    let record=match &c {
        Ok(completion) if !matches!(completion.stop_reason,StopReason::Cancelled) =>
            ordinary_record(ids,*completion,Ghost(weights),Ghost(request),Ghost(capacity)),
        Ok(_)=>{
            let mut empty=[0u8;wire::RESPONSE_BYTES];
            wire::encode_reply(&v3_decode::Reply{first:0,second:0,count:0,valid:false},false,&mut empty);
            empty
        },
        Err(_)=>numerical_record(Ghost(weights),Ghost(request)),
    };
    (c,record)
}
}

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
// The client authenticates all slots. Bind the token prefix in its actual
// request to the byte string supplied independently to the private reference.
pub open spec fn matches_user(user:Seq<u8>,request:Seq<u8>)->bool {
    let prompt=Seq::new(wire::word_at(request,4) as nat,|i:int| wire::word_at(request,8+4*i));
    v3_prompt::prepared_model(user)==Ok(prompt)
}

pub fn client_request(user:&str)->(r:Result<[u8;wire::REQUEST_BYTES],tokenizer::TokenizerError>)
    ensures (crate::prompt_admission::tables() && crate::prompt_admission::composition_rows()
        && crate::prompt_admission::decomposition_rows() && crate::prompt_admission::ascii_template())
        ==> (r.is_ok() == (user.spec_bytes().len()<=v3_prompt::INPUT_BYTES)),
    match r {
        Ok(body)=>matches_user(user.spec_bytes(),body@) &&
            (crate::prompt_admission::tables() ==> wire::valid_request(body@)),
        Err(e)=>v3_prompt::prepared_model(user.spec_bytes())==Err(e),
    },
{
    let mut ids=[0;v3_prompt::PREFILL_SLOTS];
    proof {
        if crate::prompt_admission::tables() && crate::prompt_admission::composition_rows()
            && crate::prompt_admission::decomposition_rows() && crate::prompt_admission::ascii_template()
            && user.spec_bytes().len()<=v3_prompt::INPUT_BYTES {
            vstd::utf8::encode_utf8_valid_utf8(user@);
            crate::prompt_admission::bounded_prompt(user.spec_bytes());
        }
    }
    let used=v3_prompt::prepare(user,&mut ids)?;
    let mut body=[0;wire::REQUEST_BYTES];
    wire::encode_request(&ids,used as u32,&mut body);
    proof {
        let words=Seq::new(used as nat,|i:int| wire::word_at(body@,8+4*i));
        assert(words =~= ids@.take(used as int));
        if crate::prompt_admission::tables() {
            crate::prompt_admission::accepted(user.spec_bytes(),words);
            assert forall|j:int| 0<=j<v3_prompt::PREFILL_SLOTS implies {
                let id=#[trigger] wire::word_at(body@,8+4*j);
                id<qwen3::VOCAB && (j>=used ==> id==0)
            } by {
                assert(wire::word_at(body@,8+4*j)==ids@[j]);
                if j<used {assert(words[j]==ids@[j]);}
                else {assert(ids@[j]==0);}
            }
        }
    }
    Ok(body)
}

// Fresh preparation on the protected side cannot reject a byte string
// already encoded by the client. Under the admitted request and decoder
// conditions every ordinary return supplies a genuine padded record.
pub fn reference_user<F:FnMut()->bool>(decoder:&mut Decoder,user:&str,logits:&mut [f32],
    cancelled:F,Ghost(request):Ghost<Seq<u8>>) -> (out:Option<([u8;wire::RESPONSE_BYTES],bool)>)
    requires native_float::native_model(),old(decoder).valid(),forall|f:F| f.requires(()),
        old(decoder).limit()>=v3_prompt::PREFILL_SLOTS+2,old(logits).len()==qwen3::VOCAB,
        wire::valid_request(request),matches_user(user.spec_bytes(),request),
    ensures out.is_some(),wire::genuine(old(decoder).model_weights(),request,out.unwrap().0@,out.unwrap().1),
{
    let mut ids=[0;v3_prompt::PREFILL_SLOTS];
    let used=v3_prompt::prepare(user,&mut ids).ok()?;
    let prompt=&ids[..used];
    assert(prompt@ =~= ids@.take(used as int));
    let (status,record)=ordinary_generation(decoder,prompt,logits,cancelled,Ghost(request));
    let stopped=matches!(status,Ok(c) if matches!(c.stop_reason,StopReason::Cancelled));
    Some((record,stopped))
}
}

verus! {
// Both arms have computed a genuine fixed-width record. A missing local
// receipt, missed cutoff, wrong recipient or stopped private poll can still
// suppress the delivery. The public observer sees the cutoff independently.
pub proof fn generated_port_cut(weights:Seq<f32>,request:Seq<u8>,left:Seq<u8>,right:Seq<u8>,
    stop_left:bool,stop_right:bool,cut:nat,joined_left:Option<nat>,ticket:Option<nat>,prepared:Option<nat>,
    reached_left:bool,reached_right:bool,owner:Address,dest:Address,grant:bool)
    requires wire::genuine(weights,request,left,stop_left),wire::genuine(weights,request,right,stop_right),
    ensures ({
        let a=crate::receipt_delivery::on_time(joined_left,cut);
        let b=crate::receipt_delivery::on_time(crate::receipt_delivery::both_complete(ticket,prepared),cut);
        let seen_left=if reached_left {Some(a)} else {None};
        let seen_right=if reached_right {Some(b)} else {None};
        let l=if reached_left && a && grant && owner==dest {Some(addressed::reply(owner,left))} else {None};
        let r=if reached_right && b && grant && owner==dest {Some(addressed::reply(owner,right))} else {None};
        let payload_diff=stop_left!=stop_right && !(wire::zero_reply(left) && wire::zero_reply(right));
        ((seen_left,l)!=(seen_right,r)) == (seen_left!=seen_right ||
            (reached_left && reached_right && a && b && grant && owner==dest && payload_diff))
    }),
{
    if stop_left==stop_right {
        canonical(weights,request,left,right,stop_left);
    } else if wire::zero_reply(left) && wire::zero_reply(right) {
        canonical(weights,request,left,right,true);
    }
}
}

use crate::public_dispatcher as dispatch;
verus! {
// Native success follows the positive, completed dispatcher send and worker
// join. The new protected cover reader also waits for the observed public
// byte and child success. Progress tracks remaining private operations to
// the observer's stopped prefix (join, decode, and the addressed handoff).
pub open spec fn returned_positive(v:dispatch::View)->bool {
    v.2 matches Some((b,a)) && b && a.result is Accepted && a.returned.is_some()
}

pub struct PrivateCut {
    pub owner:Address,pub dest:Address,
    pub genuine_progress:bool,pub cover_progress:bool,pub observed_positive:bool,
}

pub open spec fn delivered_text(v:dispatch::View,cut:PrivateCut,record:Seq<u8>,actual:bool)
    ->Option<joint::PrivateReply>
{
    let progress=if actual {cut.genuine_progress} else {cut.cover_progress && cut.observed_positive};
    if returned_positive(v) && progress && cut.owner==cut.dest {
        match text(record) {
            Some(bytes)=>Some(addressed::reply(cut.owner,bytes)),
            None=>None,
        }
    } else {None}
}

// Complete addressed text, including Some(empty). Earlier stream prefixes
// and exact recipient times are carried in H. Both genuine records are
// computed for the same request under the same weights.
pub proof fn dispatcher_text_cut<H>(e:dispatch::Epoch<H>,cut:PrivateCut,weights:Seq<f32>,request:Seq<u8>,
    left:Seq<u8>,right:Seq<u8>,stop_l:bool,stop_r:bool)
    requires wire::genuine(weights,request,left,stop_l),wire::genuine(weights,request,right,stop_r),
    ensures ({
        let a=dispatch::stopped(e,true);
        let b=dispatch::stopped(e,false);
        let l=delivered_text(a.0,cut,left,true);
        let r=delivered_text(b.0,cut,right,false);
        &&& l.is_some() && r.is_some() ==> l==r
        &&& ((a,l)!=(b,r))==(dispatch::dispatch_difference(e) || l.is_some()!=r.is_some())
    }),
{
    dispatch::queue_dispatch(e);
    if stop_l {assert(text(left).is_none());}
    if stop_r {assert(text(right).is_none());}
    if !stop_l && !stop_r {canonical(weights,request,left,right,false);}
}

pub proof fn pending_private_cut(v:dispatch::View,cut:PrivateCut,record:Seq<u8>)
    requires v.2 matches Some((b,a)) && b && a.result is PendingAfterEnqueue,
    ensures delivered_text(v,cut,record,true).is_none(),
            delivered_text(v,cut,record,false).is_none(),
{}
}

verus! {
pub struct GeneratedPair<H> {
    pub epoch:dispatch::Epoch<H>,pub port:PrivateCut,pub weights:Seq<f32>,pub request:Seq<u8>,
    pub left:Seq<u8>,pub right:Seq<u8>,pub stop_l:bool,pub stop_r:bool,
}
pub open spec fn generated_pair<H>(p:GeneratedPair<H>)->bool {
    wire::genuine(p.weights,p.request,p.left,p.stop_l)
        && wire::genuine(p.weights,p.request,p.right,p.stop_r)
}
pub type DeliveredView<H> = ((dispatch::View,H),Option<joint::PrivateReply>);
pub open spec fn final_view<H>(p:GeneratedPair<H>,actual:bool)->DeliveredView<H> {
    let public=dispatch::stopped(p.epoch,actual);
    (public,delivered_text(public.0,p.port,if actual {p.left} else {p.right},actual))
}
pub open spec fn charged<H>(p:GeneratedPair<H>)->bool {
    dispatch::dispatch_difference(p.epoch) || final_view(p,true).1.is_some()!=final_view(p,false).1.is_some()
}

pub proof fn joined_text_bound<H>(n:nat,row:spec_fn(nat)->GeneratedPair<H>,test:spec_fn(DeliveredView<H>)->bool)
    requires forall|i:nat| i<n ==> generated_pair(#[trigger] row(i)),
    ensures ({
        let a=|i:nat| test(final_view(row(i),true));
        let b=|i:nat| test(final_view(row(i),false));
        let count=crate::release_jitter::line(0,n,|i:nat| charged(row(i)));
        &&& crate::release_jitter::line(0,n,a)<=crate::release_jitter::line(0,n,b)+count
        &&& crate::release_jitter::line(0,n,b)<=crate::release_jitter::line(0,n,a)+count
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        let p=row(i);
        joined_text_bound(i,row,test);
        dispatcher_text_cut(p.epoch,p.port,p.weights,p.request,p.left,p.right,p.stop_l,p.stop_r);
    }
}
}
