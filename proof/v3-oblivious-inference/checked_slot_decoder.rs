//! Bounded Qwen semantics of the immutable record actually taken from the direct slot.
use crate::{immutable_checkpoint_handoff as file, isolated_qwen as qwen,
    joined_slot_handoff as slot, sealed_reader};
use slot::owner;
use confined_inference::{decoder::bf16_weights,v3_prompt,v3_wire as wire};
use vstd::prelude::*;

verus! {

// The private worker binding is needed only for a candidate which actually
// wins registration. A late/invalid/duplicate candidate can be arbitrary.
pub open spec fn worker_binding(work:Seq<owner::Step>,weights:Seq<f32>,user:Seq<u8>,stop:bool)
    ->bool decreases work.len()
{
    if work.len()==0 {true} else {
        let p=work.drop_last();
        let old=owner::run(p).registered;
        let new=owner::run(work).registered;
        worker_binding(p,weights,user,stop) && ((old.is_none() && new.is_some()) ==>
            exists|req:Seq<u8>| qwen::request_for(user,req) && wire::genuine(weights,req,new.unwrap().1,stop))
    }
}

pub proof fn evaluated_registration(weights:Seq<f32>,user:Seq<u8>,request:Seq<u8>,record:Seq<u8>,
    stop:bool,work:Seq<owner::Step>)
    requires qwen::request_for(user,request),wire::genuine(weights,request,record,stop),
    ensures record==qwen::evaluator(weights)(user,stop),forall|time:int| worker_binding(work,weights,user,stop) ==>
        #[trigger] worker_binding(work.push(owner::Step::Candidate(time,record)),weights,user,stop),
{
    qwen::implements(weights,user,request,record,stop);
    assert forall|time:int| worker_binding(work,weights,user,stop) implies
        #[trigger] worker_binding(work.push(owner::Step::Candidate(time,record)),weights,user,stop) by {
        let end=work.push(owner::Step::Candidate(time,record));
        assert(end.drop_last()==work);
        if owner::run(work).registered.is_none() && owner::run(end).registered.is_some() {
            assert(owner::run(end).registered.unwrap().1==record);
            assert(qwen::request_for(user,request) && wire::genuine(weights,request,record,stop));
        }
    }
}

// The fixed-round addressed helper calls evaluate even when the received
// request is refused. On admitted input its returned record discharges the
// worker premise at every possible registration time, including late offers.
pub fn evaluate_candidate<F:FnMut()->bool>(
    decoder:&mut confined_inference::decoder::Decoder, logits:&mut [f32],
    request:&[u8;wire::REQUEST_BYTES], cancelled:&mut F,
    Ghost(user):Ghost<Seq<u8>>, Ghost(work):Ghost<Seq<owner::Step>>)
    ->(out:([u8;wire::RESPONSE_BYTES],bool))
    requires confined_inference::native_float::native_model(),old(decoder).valid(),
        old(decoder).limit()>=v3_prompt::PREFILL_SLOTS+2,old(logits).len()==confined_inference::qwen3::VOCAB,
        forall|f:F| f.requires(()), qwen::request_for(user,request@),
    ensures ({
        let weights=old(decoder).model_weights();
        &&& out.0@==qwen::evaluator(weights)(user,out.1)
        &&& forall|time:int| worker_binding(work,weights,user,out.1) ==>
            #[trigger] worker_binding(work.push(owner::Step::Candidate(time,out.0@)),weights,user,out.1)
    }),
{
    let ghost weights=decoder.model_weights();
    let mut record=[0u8;wire::RESPONSE_BYTES];
    let stop=wire::evaluate(decoder,logits,request,&mut record,cancelled);
    proof { evaluated_registration(weights,user,request@,record@,stop,work); }
    (record,stop)
}

pub(crate) proof fn registered(work:Seq<owner::Step>,weights:Seq<f32>,user:Seq<u8>,stop:bool)
    requires worker_binding(work,weights,user,stop),owner::run(work).registered.is_some(),
    ensures user.len()<=v3_prompt::INPUT_BYTES &&
        owner::run(work).registered.unwrap().1==qwen::evaluator(weights)(user,stop),
        stop ==> sealed_reader::text(owner::run(work).registered.unwrap().1).is_none(),
    decreases work.len()
{
    let p=work.drop_last();
    if owner::run(p).registered.is_some() {
        registered(p,weights,user,stop);
    } else {
        let record=owner::run(work).registered.unwrap().1;
        let r=choose|r:Seq<u8>|qwen::request_for(user,r) && wire::genuine(weights,r,record,stop);
        qwen::implements(weights,user,r,record,stop);
    }
}

// Decoder completion has no free result parameter: it runs the same sealed
// reader used by the executable below. A killed decoder uses ConsumerFailed.
// A stop immediately before decoder return has a frozen input but no result.
pub open spec fn decoder_returns(t:Seq<slot::Cut>,f:Option<Seq<u8>>)->bool decreases t.len() {
    if t.len()==0 {true} else {
        let p=t.drop_last(); let s=slot::run(p,f);
        decoder_returns(p,f) && (s.phase is Closed && s.consumer_open && s.input.is_some() ==>
            match t.last() {slot::Cut::DecodeReturned(r)=>r==sealed_reader::text(s.input.unwrap()),_=>true})
    }
}

pub open spec fn completed(t:Seq<slot::Cut>,f:Option<Seq<u8>>)->bool decreases t.len() {
    if t.len()==0 {false} else {
        let p=t.drop_last(); let s=slot::run(p,f);
        completed(p,f) || (s.phase is Closed && s.consumer_open && s.input.is_some()
            && t.last() is DecodeReturned)
    }
}

proof fn exact_return(t:Seq<slot::Cut>,f:Option<Seq<u8>>)
    requires decoder_returns(t,f),
    ensures ({
        let s=slot::run(t,f);
        &&& completed(t,f) ==> s.input.is_some() && !s.consumer_open
        &&& s.decoded==(if completed(t,f) {sealed_reader::text(s.input.unwrap())} else {None})
    }),
    decreases t.len()
{
    if t.len()>0 {
        let p=t.drop_last();
        exact_return(p,f);
        slot::stopped(p,f);
    }
}

// Exec-to-trace bridge. A completed open generates an admissible next cut,
// preserving the distinction between Some(empty) and a decoder rejection.
pub fn open_taken<'a,const N:usize>(record:&[u8],scratch:&'a mut [u8;N],
    Ghost(t):Ghost<Seq<slot::Cut>>,Ghost(f):Ghost<Option<Seq<u8>>>)->(out:Option<&'a [u8]>)
    requires sealed_reader::supported_capacity(N),
        decoder_returns(t,f),slot::run(t,f).input==Some(record@),slot::run(t,f).consumer_open,
    ensures ({
        let bytes=match out {Some(b)=>Some(b@),None=>None};
        let end=t.push(slot::Cut::DecodeReturned(bytes));
        &&& decoder_returns(end,f) && completed(end,f)
        &&& slot::run(end,f).decoded==bytes && bytes==sealed_reader::text(record@)
    })
{
    let out=sealed_reader::open_record(record,scratch);
    proof {
        slot::stopped(t,f);
        let bytes=match out {Some(b)=>Some(b@),None=>None};
        let end=t.push(slot::Cut::DecodeReturned(bytes));
        assert(end.drop_last() =~= t);
    }
    out
}

pub proof fn stopped_qwen<D>(image:Seq<u8>,selected:Seq<u8>,hash_rows:Seq<file::Reply>,
    load_rows:Seq<file::Reply>,mode:file::Mode,digest:spec_fn(Seq<u8>)->D,
    before:Seq<owner::Step>,q:int,ticket:bool,later:Seq<owner::Step>,cuts:Seq<slot::Cut>,
    user:Seq<u8>,stop:bool)
    requires file::faithful(image,hash_rows,file::Mode::HashBySize),file::faithful(image,load_rows,mode),
        file::pass(hash_rows,file::Mode::HashBySize,image.len()).phase is Done,
        file::pass(load_rows,mode,image.len()).phase is Done,
        digest(file::pass(hash_rows,file::Mode::HashBySize,image.len()).bytes)==digest(selected),
        q>=0,owner::run(before).bit.is_none(),
        worker_binding(before,bf16_weights(file::pass(load_rows,mode,image.len()).bytes),user,stop),
        decoder_returns(cuts,owner::joined_record(owner::run(before.push(owner::Step::Cutoff(q,ticket))+later),true)),
    ensures ({
        let frozen=owner::joined_record(owner::run(before.push(owner::Step::Cutoff(q,ticket))+later),true);
        let s=slot::run(cuts,frozen);
        let evaluated=qwen::evaluator(bf16_weights(image))(user,stop);
        let ideal=qwen::evaluator(bf16_weights(selected))(user,stop);
        &&& s.input.is_some() ==> ticket && user.len()<=v3_prompt::INPUT_BYTES && s.input==Some(evaluated)
        &&& s.decoded==(if completed(cuts,frozen) {sealed_reader::text(evaluated)} else {None})
        &&& s.decoded==Some(Seq::empty()) <==> completed(cuts,frozen) && sealed_reader::text(evaluated)==Some(Seq::empty())
        &&& s.decoded.is_none() <==> !completed(cuts,frozen) || sealed_reader::text(evaluated).is_none()
        &&& crate::answer_length::table_bound() && crate::answer_length::complete_table() ==> (
            s.decoded.is_some()==(completed(cuts,frozen) && wire::addressed_answer(evaluated))
            && (s.decoded matches Some(bytes) ==> bytes.len()<=wire::DELIVERY_CAPACITY)
        )
        &&& stop ==> s.decoded.is_none()
        &&& completed(cuts,frozen) ==> s.takes==1 && s.input.is_some()
        &&& !ticket || user.len()>v3_prompt::INPUT_BYTES ==> !completed(cuts,frozen) && s.input.is_none()
        &&& ((s.input.is_some() && s.input!=Some(ideal)) ||
              (completed(cuts,frozen) && s.decoded!=sealed_reader::text(ideal))) ==>
            image!=selected && digest(image)==digest(selected)
    })
{
    let f=owner::joined_record(owner::run(before.push(owner::Step::Cutoff(q,ticket))+later),true);
    let loaded=file::pass(load_rows,mode,image.len()).bytes;
    file::checked_decoder_image(image,selected,hash_rows,load_rows,mode,digest);
    file::exact_prefix(image,load_rows,mode);
    slot::frozen_input(before,q,ticket,later,cuts);
    slot::stopped(cuts,f);
    exact_return(cuts,f);
    if crate::answer_length::table_bound() && crate::answer_length::complete_table() {
        sealed_reader::answer_presence(qwen::evaluator(bf16_weights(image))(user,stop));
    }
    if slot::run(cuts,f).input.is_some() {registered(before,bf16_weights(loaded),user,stop);}
}

} // verus!
