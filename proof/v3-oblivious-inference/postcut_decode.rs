//! Genuine recipient private decoding after the public cutoff and both joins.
use crate::{checked_slot_reads as reads, isolated_qwen as qwen, refused_exchange as ex,
    readiness_checkpoint::{padded_response,qualifying}, sealed_reader};
use confined_inference::v3_wire as wire;
use confined_boundary::records::RESPONSE_HEADER;
use vstd::prelude::*;

verus! {

// Each stage may still be pending or fail. The new second lock is reached
// only after both successful joins; an empty or poisoned final slot returns
// an error and cannot open the output descriptor.
pub enum AfterJoin { Pending, Failed, Decode(bool) }

pub open spec fn next_stage(out:ex::Exchange,first:bool,published:u64,deadline:u64,
    sample:ex::Progress,latch:ex::Progress,dispatch:ex::Progress,worker:ex::Progress,
    take:ex::Progress) -> AfterJoin {
    let received=match out.path {ex::Path::Read(r)=>r.read is Delivered,_=>false};
    let ready=ex::checkpoint(ex::Role::Genuine,out,if first {Some(published)} else {None},deadline,
        sample,ex::Ticket::Pending,true,None).local;
    let progress=if !(sample is Done) {sample} else if !(latch is Done) {latch}
        else if !(dispatch is Done) {dispatch} else if !(worker is Done) {worker} else {take};
    match progress {
        ex::Progress::Pending=>AfterJoin::Pending, ex::Progress::Failed=>AfterJoin::Failed,
        ex::Progress::Done=>if received {AfterJoin::Decode(ready)} else {AfterJoin::Failed},
    }
}

pub proof fn join_errors(out:ex::Exchange,first:bool,published:u64,deadline:u64,
    sample:ex::Progress,latch:ex::Progress,dispatch:ex::Progress,worker:ex::Progress,take:ex::Progress)
    ensures ({
        let next=next_stage(out,first,published,deadline,sample,latch,dispatch,worker,take);
        &&& (next is Decode)==(sample is Done && latch is Done && dispatch is Done && worker is Done &&
            take is Done && (out.path matches ex::Path::Read(r) && r.read is Delivered))
        &&& sample is Failed || (sample is Done && latch is Failed) ==> next is Failed
        &&& sample is Pending || (sample is Done && latch is Pending) ==> next is Pending
        &&& sample is Done && latch is Done && dispatch is Done && worker is Done && take is Pending ==> next is Pending
        &&& sample is Done && latch is Done && dispatch is Done && worker is Done && take is Failed ==> next is Failed
    }),
{

}

// Sampling reads the slot without taking its response. A worker that obtains
// the lock later cannot turn that sampled zero into a positive readiness bit.
pub proof fn two_locks(out:ex::Exchange, storage:Seq<u8>, first:bool, published:u64, deadline:u64,
    joined:bool, sample:ex::Progress)
    requires out.path matches ex::Path::Read(r) ==> (
        r.candidate.is_some()==ex::eligible(out.admitted,r.read,storage) &&
        (r.candidate matches Some(b) ==> r.read matches date_boundary::client::ReadResult::Delivered(0,n)
            && b@==padded_response::body(storage,n))),
    ensures ({
        let at_cut=if first { Some(published) } else { None };
        let cut=ex::checkpoint(ex::Role::Genuine,out,at_cut,deadline,sample,ex::Ticket::Pending,joined,None);
        &&& cut.local == (sample is Done && first && published<deadline &&
            (out.path matches ex::Path::Read(r) && ex::eligible(out.admitted,r.read,storage)))
        &&& cut.private.is_some() == (cut.local && joined)
        &&& cut.private matches Some(body) ==> out.path matches ex::Path::Read(r) &&
            r.read matches date_boundary::client::ReadResult::Delivered(0,n) && body==padded_response::body(storage,n)
        &&& !out.admitted || !first || published>=deadline || !joined ==> cut.private.is_none()
    }),
{}

}

verus! {

pub open spec fn sentinel()->Seq<u8> {
    seq![0x56u8,0x33u8,0x41u8,0x31u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8]
}

fn select_record(record:&mut [u8;wire::RESPONSE_BYTES],allowed:bool)
    ensures final(record)@ == if allowed {old(record)@} else {sentinel()},
{
    let dummy=[0x56u8,0x33,0x41,0x31,0,0,0,0,0,0,0,0,0,0,0,0];
    assert(dummy@ =~= sentinel());
    assert(wire::word_at(sentinel(),0)==wire::ANSWER) by(compute_only);
    let mask=core::hint::black_box(0u8.wrapping_sub(allowed as u8));
    let mut i=0;
    while i<wire::RESPONSE_BYTES
        invariant i<=wire::RESPONSE_BYTES, dummy@==sentinel(),
            mask==if allowed {255u8} else {0u8},
            forall|j:int| 0<=j<wire::RESPONSE_BYTES ==> #[trigger] record@[j] ==
                if j<i && !allowed {dummy@[j]} else {old(record)@[j]},
        decreases wire::RESPONSE_BYTES-i,
    {
        let byte=record[i]; let fallback=dummy[i];
        assert((byte & mask) | (fallback & !mask) == if allowed {byte} else {fallback})
            by(bit_vector) requires mask==if allowed {255u8} else {0u8};
        record[i]=(byte & mask) | (fallback & !mask);
        i+=1;
    }
    assert(record@ =~= if allowed {old(record)@} else {sentinel()});
}

// Successful empty answers remain authorized. The zero-count V3A1 record
// exercises the full two-slot private decoder and cannot authorize any text.
pub open spec fn authorized(storage:Seq<u8>,used:usize,status:u8,ready:bool)->Option<Seq<u8>> {
    if ready && status==0 && used==RESPONSE_HEADER+wire::RESPONSE_BYTES {
        sealed_reader::text(padded_response::body(storage,used))
    } else {None}
}

pub enum Decision { NoReady, Channel, NoReply, Answer(usize) }
pub struct Decoded {pub record: [u8;wire::RESPONSE_BYTES],pub decision:Decision, pub release_len:Option<usize>}

// The linked genuine return reads status and disposition as bytes. OR,
// SETNE and OR with the negated readiness byte feed its single refusal jump.
pub open spec fn native_releases(ready:bool,status:u8,disposition:u8)->bool {
    let invalid=if (status | disposition)!=0 {1u8} else {0u8};
    (invalid | ((if ready {1u8} else {0u8}) ^ 1u8))==0
}

pub proof fn native_release_condition(ready:bool,status:u8,disposition:u8)
    ensures native_releases(ready,status,disposition)==(ready && status==0 && disposition==0),
{
    assert(((status | disposition)==0)==(status==0 && disposition==0)) by(bit_vector);
    assert((0u8 ^ 1u8)==1u8 && (1u8 ^ 1u8)==0u8 &&
           (0u8 | 0u8)==0u8 && (1u8 | 0u8)==1u8 &&
           (0u8 | 1u8)==1u8 && (1u8 | 1u8)==1u8) by(bit_vector);
}

pub fn finish(storage:&[u8],used:usize,status:u8,ready:bool,text:&mut [u8;wire::DELIVERY_CAPACITY])->(out:Decoded)
    requires RESPONSE_HEADER<=used<=storage.len(), crate::answer_length::table_bound(),crate::answer_length::complete_table(),
    ensures
        out.record@==if ready && status==0 && used==RESPONSE_HEADER+wire::RESPONSE_BYTES
            {padded_response::body(storage@,used)} else {sentinel()},
        out.release_len.is_some()==(out.decision is Answer),
        forall|tag:u8| (tag==0)==wire::addressed_answer(out.record@) ==>
            #[trigger] native_releases(ready,status,tag)==out.release_len.is_some(),
        out.release_len matches Some(n) ==> n<=wire::DELIVERY_CAPACITY &&
            authorized(storage@,used,status,ready)==Some(final(text)@.take(n as int)),
        (out.decision is NoReady)==!ready, (out.decision is Channel)==(ready && status!=0),
        match out.decision {
            Decision::Answer(n)=>n<=wire::DELIVERY_CAPACITY && authorized(storage@,used,status,ready)==Some(final(text)@.take(n as int)),
            _=>authorized(storage@,used,status,ready).is_none(),
        },
        !(out.decision is Answer) ==> forall|j:int| 0<=j<wire::DELIVERY_CAPACITY ==> #[trigger] final(text)@[j]==0u8,
{
    let (mut record,_)=padded_response::copy_and_qualify(storage,used,status);
    let complete=status==0;
    let exact=used==RESPONSE_HEADER+wire::RESPONSE_BYTES;
    select_record(&mut record,ready & exact & complete);
    let reply=wire::decode_for_delivery(&record,&mut [0;2],text);
    proof {
        
        sealed_reader::answer_presence(record@);
        if wire::decodable_reply(record@) {
            sealed_reader::enrolled_delivery(record@);
            assert(sealed_reader::tokens(record@)==seq![wire::word_at(record@,8),wire::word_at(record@,12)].take(wire::word_at(record@,4) as int));
            if reply.disposition==wire::ReplyDisposition::Answer {
                assert(sealed_reader::text(record@)==Some(text@.take(reply.len as int)));
            } else {
                assert(sealed_reader::text(record@).is_none());
            }
        } else {
            assert(reply.disposition==wire::ReplyDisposition::Refused);
        }
        if !(ready && exact && complete) {
            assert(record@==sentinel());
            assert(wire::word_at(sentinel(),4)==0) by(compute_only);
            assert(!wire::decodable_reply(record@));
            assert(reply.disposition==wire::ReplyDisposition::Refused);
        }
        if reply.disposition!=wire::ReplyDisposition::Answer {
            assert(reply.len==0);
            assert(text@.skip(0) =~= text@);
            assert(confined_inference::tokenizer::verified_core::zero_bytes(text@));
        }
    }
    let answer=matches!(reply.disposition,wire::ReplyDisposition::Answer);
    let release=ready & complete & answer;
    assert forall|tag:u8| (tag==0)==wire::addressed_answer(record@) implies
        #[trigger] native_releases(ready,status,tag)==release by {
        native_release_condition(ready,status,tag);
    }
    assert(release==(ready && complete && answer));
    let release_len=if release {Some(reply.len)} else {None};
    let decision=if !ready {Decision::NoReady} else if !complete {Decision::Channel}
        else {match reply.disposition {wire::ReplyDisposition::Answer=>Decision::Answer(reply.len),_=>Decision::NoReply}};
    proof {
        assert(authorized(storage@,used,status,ready)==sealed_reader::text(record@));
        assert(release==(decision is Answer));
        if let Decision::Answer(n)=decision {
            assert(release_len==Some(n));
            assert(authorized(storage@,used,status,ready)==Some(text@.take(n as int)));
        } else {
            assert(reply.disposition!=wire::ReplyDisposition::Answer);
            assert(authorized(storage@,used,status,ready).is_none());
            assert forall|j:int| 0<=j<wire::DELIVERY_CAPACITY implies #[trigger] text@[j]==0u8 by {}
        }
    }
    Decoded{record,decision,release_len}
}

}

verus! {
use confined_boundary::stdout::{self,Sink,ReleaseError};

pub enum Output<E> { Withheld, OpenFailed, Written(Result<(),ReleaseError<E>>) }

// Once both joins and the final lock have succeeded, the worker's one
// represented response is available even if it missed the first lock. The
// output descriptor is opened only after the original private decision.
pub fn joined_output<S:Sink,H>(storage:&[u8],used:usize,status:u8,ready:bool,
    Ghost(out):Ghost<ex::Exchange>,Ghost(first):Ghost<bool>,Ghost(published):Ghost<u64>,Ghost(deadline):Ghost<u64>,
    Ghost(ticks):Ghost<Seq<reads::Tick<H>>>,open_succeeds:bool,sink:&mut S)->(r:Output<S::Error>)
    requires crate::answer_length::table_bound(),crate::answer_length::complete_table(),
        RESPONSE_HEADER<=used<=storage.len(),
        out.path matches ex::Path::Read(result) && result.read==date_boundary::client::ReadResult::Delivered(status,used)
            && result.candidate.is_some()==ex::eligible(out.admitted,result.read,storage@)
            && (result.candidate matches Some(b) ==> b@==padded_response::body(storage@,used)),
        ready==(first && published<deadline && out.admitted && status==0 && qualifying(padded_response::body(storage@,used))),
    ensures
        {
            let cut=ex::checkpoint(ex::Role::Genuine,out,if first {Some(published)} else {None},deadline,
                ex::Progress::Done,ex::Ticket::Pending,true,None);
            let history=reads::run(ticks,cut.private);
            &&& cut.local==ready
            &&& qwen::render(cut.private)==authorized(storage@,used,status,ready)
            &&& history.seen.is_prefix_of(reads::body(cut.private))
            &&& reads::public_rows(history.history)==reads::public_events(ticks)
        },
        (r is Withheld)==authorized(storage@,used,status,ready).is_none(),
        (r is OpenFailed)==(authorized(storage@,used,status,ready).is_some() && !open_succeeds),
        !out.admitted || !first || published>=deadline ==> r is Withheld,
        !(r is Written) ==> final(sink).written()==old(sink).written() &&
            final(sink).flushes()==old(sink).flushes() && final(sink).errors()==old(sink).errors() &&
            final(sink).zero_writes()==old(sink).zero_writes(),
        match r {
            Output::Written(result)=> {
                let bytes=authorized(storage@,used,status,ready).unwrap();
                match result {
                    Ok(())|Err(ReleaseError::Flush(_))=>final(sink).written()==old(sink).written()+bytes
                        && final(sink).flushes()==old(sink).flushes()+1,
                    _=>(exists|n:int| 0<=n<bytes.len() && final(sink).written()==old(sink).written()+bytes.take(n))
                        && final(sink).flushes()==old(sink).flushes(),
                }
            },
            _=>true,
        },

{
    proof {
        two_locks(out,storage@,first,published,deadline,true,ex::Progress::Done);
        let cut=ex::checkpoint(ex::Role::Genuine,out,if first {Some(published)} else {None},deadline,
            ex::Progress::Done,ex::Ticket::Pending,true,None);
        reads::stopped_reads(ticks,cut.private);
        let h=reads::run(ticks,cut.private);
        assert(h.seen =~= reads::body(cut.private).subrange(0,h.seen.len() as int));
        assert(qwen::render(cut.private)==authorized(storage@,used,status,ready));
    }
    let mut text=[0u8;wire::DELIVERY_CAPACITY];
    let decoded=finish(storage,used,status,ready,&mut text);
    let n=match decoded.release_len {Some(n)=>n,None=>return Output::Withheld};
    let bytes=vstd::slice::slice_subrange(&text,0,n);
    let authorized=stdout::authorize(status==0,bytes).unwrap();
    if !open_succeeds {return Output::OpenFailed;}
    let ghost b=authorized.payload();
    let ghost prior=sink.written();
    let result=authorized.write_to(sink);
    proof {
        assert(b==self::authorized(storage@,used,status,ready).unwrap());
        let cut=ex::checkpoint(ex::Role::Genuine,out,if first {Some(published)} else {None},deadline,
            ex::Progress::Done,ex::Ticket::Pending,true,None);
        assert(qwen::render(cut.private)==Some(b));
        assert(cut.local==ready);
        assert(out.admitted && first && published<deadline);
        assert(open_succeeds);
        match result {
            Ok(())|Err(ReleaseError::Flush(_))=>{ assert(sink.written()==prior+b && sink.flushes()==old(sink).flushes()+1); }
            _=>{assert(exists|n:int| 0<=n<b.len() && sink.written()==prior+b.take(n));
                assert(sink.flushes()==old(sink).flushes());}
        }
        let h=reads::run(ticks,cut.private);
        assert(h.seen.is_prefix_of(reads::body(cut.private)));
        assert(reads::public_rows(h.history)==reads::public_events(ticks));
    }
    Output::Written(result)
}

}

verus! {
use crate::joined_slot_handoff::{self as slot, owner};

// At the single sidecar call, the positive record comes from the detached
// joined slot. A zero receipt carries only its authenticated timestamp.
pub open spec fn sidecar_input(receipt:Option<(u64,bool)>,zero_gate:Option<u64>,
    closing:bool,forwarded:bool,taken:Option<Seq<u8>>) -> Option<Seq<u8>> {
    if closing || !forwarded {None} else {
        match receipt {
            Some((_,true)) => taken,
            Some((stamp,false)) if zero_gate==Some(stamp) => Some(sentinel()),
            _ => None,
        }
    }
}

pub proof fn cover_sidecar(before:Seq<owner::Step>,q:int,ticket:bool,later:Seq<owner::Step>,cuts:Seq<slot::Cut>,
    receipt:Option<(u64,bool)>,zero_gate:Option<u64>,closing:bool,forwarded:bool)
    requires q>=0, owner::run(before).bit.is_none(),
    ensures ({
        let frozen=owner::joined_record(owner::run(before.push(owner::Step::Cutoff(q,ticket))+later),true);
        let taken=slot::run(cuts,frozen).input;
        let input=sidecar_input(receipt,zero_gate,closing,forwarded,taken);
        &&& input matches Some(record) ==> !closing && forwarded && record.len()==wire::RESPONSE_BYTES
        &&& receipt.is_none() ==> input.is_none()
        &&& (receipt matches Some((_,true))) && !closing && forwarded ==> input==taken
        &&& receipt matches Some((stamp,false)) ==> (
            input.is_some()==(!closing && forwarded && zero_gate==Some(stamp)) &&
            (input.is_some() ==> input==Some(sentinel()) && sealed_reader::text(input.unwrap()).is_none()))
        &&& (receipt matches Some((_,true))) && input.is_some() ==> ticket &&
            cuts.contains(slot::Cut::WaitReturned(true)) && cuts.contains(slot::Cut::ChildStatus(0)) &&
            cuts.contains(slot::Cut::GatePassed) && cuts.contains(slot::Cut::TakeSlot) &&
            input==Some(owner::run(before).registered.unwrap().1) && input==frozen
        &&& (input matches Some(record) && sealed_reader::text(record).is_some()) ==>
            receipt.is_some() && receipt.unwrap().1 && input==taken && taken==frozen && ticket
    })
{
    let frozen=owner::joined_record(owner::run(before.push(owner::Step::Cutoff(q,ticket))+later),true);
    slot::frozen_input(before,q,ticket,later,cuts);
    slot::stopped(cuts,frozen);
    assert(wire::word_at(sentinel(),4)==0) by(compute_only);
    assert(!wire::decodable_reply(sentinel()));
}

// For a completed write after the confirmed slot handoff, bind CPU cost
// and the accepted cursor to the same record that supplies addressed reads.
pub proof fn joined_sidecar_writer(before:Seq<owner::Step>,q:int,ticket:bool,later:Seq<owner::Step>,
    cuts:Seq<slot::Cut>,stamp:u64,bit:bool,retries:Seq<int>)
    requires q>=0,owner::run(before).bit.is_none(),
        crate::answer_length::table_bound(),crate::answer_length::complete_table(),
    ensures ({
        let frozen=owner::joined_record(owner::run(before.push(owner::Step::Cutoff(q,ticket))+later),true);
        let taken=slot::run(cuts,frozen).input;
        let input=sidecar_input(Some((stamp,bit)),Some(stamp),false,true,taken);
        let length=reads::body(input).len();
        let status=if qwen::render(input).is_some() {0int} else {65int};
        let s=sealed_reader::sidecar_writer(length,status,retries);
        let done=sealed_reader::sidecar_step(s,length,status,(length-s.sent) as int);
        &&& input.is_some() && sealed_reader::retry_prefix(length,retries) ==> {
            &&& done.sent==length && done.exit==Some(status)
            &&& done.cost==21+7*sealed_reader::interrupts(retries)+14*(retries.len()-sealed_reader::interrupts(retries))
            &&& !bit ==> done.sent==0 && done.exit==Some(65int)
            &&& done.sent>0 ==> bit && ticket && input==frozen && input==taken
        }
    })
{
    let frozen=owner::joined_record(owner::run(before.push(owner::Step::Cutoff(q,ticket))+later),true);
    let input=sidecar_input(Some((stamp,bit)),Some(stamp),false,true,slot::run(cuts,frozen).input);
    cover_sidecar(before,q,ticket,later,cuts,Some((stamp,bit)),Some(stamp),false,true);
    if let Some(record)=input {
        if sealed_reader::retry_prefix(reads::body(input).len(),retries) {
            sealed_reader::sidecar_decoded_cost(record,retries);
        }
    }
}

// The read contract preserves stream order. Only a complete 17-byte frame
// reaches the two fixed-width loads and the call into the reply decoder.
pub open spec fn gated_frame(bytes:Seq<u8>) -> Option<Seq<u8>> {
    if bytes.len()!=17 {None} else {
        Some(Seq::new(16,|i:int| slot::gated_byte(bytes[0],bytes[1+i],sentinel()[i])))
    }
}

pub open spec fn source_frame(bit:bool,source:Seq<u8>) -> Seq<u8> {
    seq![if bit {1u8} else {0u8}]+source
}

pub proof fn native_frame_value(bit:bool,source:Seq<u8>,used:nat)
    requires source.len()==16, used<=17,
    ensures gated_frame(source_frame(bit,source).take(used as int))==
        if used<17 {None} else if bit {Some(source)} else {Some(sentinel())},
{
    let frame=source_frame(bit,source);
    if used==17 {
        assert(frame.take(17) =~= frame);
        let selected=gated_frame(frame).unwrap();
        let expected=if bit {source} else {sentinel()};
        assert forall|i:int| 0<=i<16 implies #[trigger] selected[i]==expected[i] by {
            assert(frame[1+i]==source[i]);
            slot::gated_byte_value(frame[0],source[i],sentinel()[i]);
        }
        assert(selected =~= expected);
    }
}

// Construct the shared native decoder's private input directly from the
// authenticated response. All lengths below refer to the ordered frame
// stream; a receiver may stop before any of its bytes become available.
pub fn genuine_frame(storage:&[u8],used:usize,status:u8,ready:bool)->(frame:[u8;17])
    requires RESPONSE_HEADER<=used<=storage.len(),
    ensures !(ready && status==0 && used==RESPONSE_HEADER+wire::RESPONSE_BYTES) ==> frame@==source_frame(false,sentinel()),
        forall|n:int| 0<=n<=17 ==> {
        let selected=gated_frame(#[trigger] frame@.take(n));
        &&& selected.is_some()==(n==17)
        &&& (match selected {Some(record)=>sealed_reader::text(record),None=>None})
            == if n==17 {authorized(storage@,used,status,ready)} else {None}
    },
{
    let (mut record,_) = padded_response::copy_and_qualify(storage,used,status);
    let enabled = ready & (status==0) & (used==RESPONSE_HEADER+wire::RESPONSE_BYTES);
    select_record(&mut record,enabled);
    let mut frame=[0u8;17];
    frame[0]=enabled as u8;
    let mut i=0;
    while i<16
        invariant i<=16, frame[0]==enabled as u8,
            forall|j:int| 0<=j<i ==> #[trigger] frame@[1+j]==record@[j],
        decreases 16-i,
    {
        frame[1+i]=record[i];
        i+=1;
    }
    proof {
        let expected=source_frame(enabled,record@);
        assert forall|j:int| 0<=j<17 implies #[trigger] frame@[j]==expected[j] by {
            if j>0 {
                assert(frame@[1+(j-1)]==record@[j-1]);
                assert(expected[j]==record@[j-1]);
            }
        }
        assert(frame@ =~= expected);
        assert(wire::word_at(sentinel(),4)==0) by(compute_only);
        assert(!wire::decodable_reply(sentinel()));
        assert forall|n:int| 0<=n<=17 implies {
            let selected=gated_frame(#[trigger] frame@.take(n));
            &&& selected.is_some()==(n==17)
            &&& (match selected {Some(r)=>sealed_reader::text(r),None=>None})
                == if n==17 {authorized(storage@,used,status,ready)} else {None}
        } by {
            native_frame_value(enabled,record@,n as nat);
        }
    }
    frame
}

// A private reference may encode different tokens that render the same
// answer. Incomplete frames, refusal and authorized empty all supply zero
// bytes. Keep decoder status and all other public events in the given ticks.
pub fn framed_recipient_reads<H>(storage:&[u8],used:usize,status:u8,ready:bool,
    Ghost(prefix):Ghost<nat>, Ghost(reference):Ghost<Option<Seq<u8>>>,
    Ghost(ticks):Ghost<Seq<reads::Tick<H>>>)->(frame:[u8;17])
    requires RESPONSE_HEADER<=used<=storage.len(), prefix<=17,
        ({
            let answer=authorized(storage@,used,status,ready);
            reads::body(reference)==(if prefix==17 && answer.is_some() {answer.unwrap()} else {Seq::empty()})
        }),
    ensures reads::run(ticks,gated_frame(frame@.take(prefix as int)))==reads::run(ticks,reference),
{
    let frame=genuine_frame(storage,used,status,ready);
    proof {
        let selected=gated_frame(frame@.take(prefix as int));
        assert(qwen::render(selected)==if prefix==17 {authorized(storage@,used,status,ready)} else {None});
        reads::same_body_reads(ticks,selected,reference);
    }
    frame
}

// Starting the private decoder can move an observable process birth. The
// earlier process has no frame before the authenticated handoff. At shared
// reader ticks its private pipe therefore gives exactly the same replies as
// the delayed decoder. Even a stop after a fragment can include EOF or error.
pub proof fn prelaunched_frame_reads<H>(early:bool,late:bool,bit:bool,source:Seq<u8>,used:nat,
    ticks:Seq<reads::Tick<H>>)
    requires source.len()==16, used<=17, late ==> early, used>0 ==> late,
    ensures ({
        let bytes=source_frame(bit,source).take(used as int);
        let a=if early {gated_frame(bytes)} else {None};
        let b=if late {gated_frame(bytes)} else {None};
        &&& a==b
        &&& reads::run(ticks,a)==reads::run(ticks,b)
        &&& reads::public_rows(reads::run(ticks,a).history)==reads::public_events(ticks)
        &&& used<17 ==> reads::run(ticks,a).published==0
    }),
{
    native_frame_value(bit,source,used);
    let bytes=source_frame(bit,source).take(used as int);
    let a=if early {gated_frame(bytes)} else {None};
    reads::stopped_reads(ticks,a);
}

pub proof fn gated_sidecar_prefix<H>(bit:bool,confirmed:bool,returned:bool,ready:Option<bool>,
    status:Option<int>,producer_closed:bool,matched:bool,forwarded:bool,consumer_closed:bool,
    published:bool,identity:bool,frozen:Option<Seq<u8>>,source:Seq<u8>,used:nat,ticks:Seq<reads::Tick<H>>)
    requires source.len()==16, used<=17, frozen.is_some() ==> source==frozen.unwrap(),
    ensures ({
        let authorized=bit && ready==Some(true) && status==Some(0int);
        let send=confirmed && returned && !producer_closed && bit==authorized && (!bit || frozen.is_some())
            && matched && forwarded && !consumer_closed && published && identity;
        let input=if send {gated_frame(source_frame(bit,source).take(used as int))} else {None};
        let s=reads::run(ticks,input);
        let seen=reads::collected(s.history);
        let physical=if returned {slot::publish_sidecar_slot(if confirmed {Some(bit)} else {None},
            producer_closed,authorized,frozen,sentinel())} else {None};
        let taken=slot::take_sidecar_slot(physical,matched,forwarded,consumer_closed,published,identity).1;
        &&& input==(if used==17 {taken} else {None})
        &&& input.is_some()==(send && used==17)
        &&& reads::public_rows(s.history)==reads::public_events(ticks)
        &&& !bit || used<17 || !send ==> seen.len()==0
        &&& seen.len()>0 ==> bit && confirmed && returned && ready==Some(true) && status==Some(0int)
            && input==frozen && seen.is_prefix_of(reads::body(frozen))
        &&& input.is_some() && !bit ==> input==Some(sentinel()) && sealed_reader::text(input.unwrap()).is_none()
    })
{
    native_frame_value(bit,source,used);
    let authorized=bit && ready==Some(true) && status==Some(0int);
    let send=confirmed && returned && !producer_closed && bit==authorized && (!bit || frozen.is_some())
        && matched && forwarded && !consumer_closed && published && identity;
    let input=if send {gated_frame(source_frame(bit,source).take(used as int))} else {None};
    slot::gated_decoder_handoff(bit,authorized,producer_closed,if confirmed {Some(bit)} else {None},
        frozen,source,sentinel());
    slot::joined_sidecar_transfer(bit,confirmed,returned,ready,status,producer_closed,matched,
        forwarded,consumer_closed,published,identity,frozen,sentinel());
    reads::stopped_reads(ticks,input);
    assert(wire::word_at(sentinel(),4)==0) by(compute_only);
    assert(!wire::decodable_reply(sentinel()));
    assert(reads::run(ticks,input).seen.is_prefix_of(reads::body(input)));
}

// Both sidecar decisions carry the notification receiver's confirmed bit
// and timestamp. Publication, object identity and the ordinary joined take
// additionally constrain the private lane.
pub open spec fn confirmed_input(receipt:Option<(u64,bool)>,gate:Option<(u64,bool)>,
    closing:bool,forwarded:bool,published:bool,same_object:bool,s:slot::State,
    frozen:Option<Seq<u8>>) -> Option<Seq<u8>> {
    if closing || !forwarded || receipt.is_none() || receipt!=gate {None} else {
        slot::sidecar_input(receipt.unwrap().1,true,published,same_object,s.slot,frozen,sentinel())
    }
}

pub proof fn confirmed_cover_sidecar<H>(before:Seq<owner::Step>,q:int,ticket:bool,later:Seq<owner::Step>,
    cuts:Seq<slot::Cut>,receipt:Option<(u64,bool)>,gate:Option<(u64,bool)>,closing:bool,
    forwarded:bool,published:bool,same_object:bool,ticks:Seq<reads::Tick<H>>)
    requires q>=0, owner::run(before).bit.is_none(), ({
        let frozen=owner::joined_record(owner::run(before.push(owner::Step::Cutoff(q,ticket))+later),true);
        let s=slot::run(cuts,frozen);
        s.phase is Announced && s.consumer_open
    }),
    ensures ({
        let frozen=owner::joined_record(owner::run(before.push(owner::Step::Cutoff(q,ticket))+later),true);
        let s=slot::run(cuts,frozen);
        let input=confirmed_input(receipt,gate,closing,forwarded,published,same_object,s,frozen);
        let taken=slot::run(cuts.push(slot::Cut::TakeSlot),frozen).input;
        let reader=reads::run(ticks,input);
        let bytes=reads::collected(reader.history);
        &&& reads::public_rows(reader.history)==reads::public_events(ticks)
        &&& bytes.len()>0 ==> receipt==gate && receipt.is_some() && receipt.unwrap().1
            && forwarded && !closing && published && same_object && ticket && input==frozen
            && bytes.is_prefix_of(reads::body(frozen))
        &&& receipt.is_none() || receipt!=gate || closing || !forwarded ==> input.is_none()
        &&& receipt.is_some() && receipt==gate ==> (
            input==sidecar_input(receipt,Some(receipt.unwrap().0),closing,forwarded,
                if published && same_object {taken} else {None}))
        &&& input.is_some() ==> input.unwrap().len()==wire::RESPONSE_BYTES
        &&& input.is_some() && !receipt.unwrap().1 ==> input==Some(sentinel())
            && sealed_reader::text(input.unwrap()).is_none()
        &&& input.is_some() && receipt.unwrap().1 ==> published && same_object && ticket
            && input==taken && input==frozen && input==Some(owner::run(before).registered.unwrap().1)
            && cuts.contains(slot::Cut::WaitReturned(true)) && cuts.contains(slot::Cut::ChildStatus(0))
    })
{
    let frozen=owner::joined_record(owner::run(before.push(owner::Step::Cutoff(q,ticket))+later),true);
    let history=cuts.push(slot::Cut::TakeSlot);
    let input=confirmed_input(receipt,gate,closing,forwarded,published,same_object,slot::run(cuts,frozen),frozen);
    reads::stopped_reads(ticks,input);
    let reader=reads::run(ticks,input);
    assert(reader.seen.is_prefix_of(reads::body(input)));
    assert(history.drop_last()==cuts);
    if let Some((stamp,bit))=receipt {
        slot::sidecar_selection(cuts,frozen,bit,true,published,same_object,sentinel());
        cover_sidecar(before,q,ticket,later,history,receipt,Some(stamp),closing,forwarded);
    }
}

}

verus! {
// Connect independently encoded requests for the same user to the two
// post-cutoff decoders. Neither equality of records nor equality of the two
// cancellation samples is required. A pending cover take contributes no text.
pub proof fn paired_cut_text(weights:Seq<f32>,user:Seq<u8>,guest_request:Seq<u8>,local_request:Seq<u8>,
    storage:Seq<u8>,used:usize,status:u8,ready:bool,guest_cancel:bool,local_cancel:bool,
    before:Seq<owner::Step>,q:int,ticket:bool,later:Seq<owner::Step>,cuts:Seq<slot::Cut>,stamp:u64)
    requires q>=0, owner::run(before).bit.is_none(), RESPONSE_HEADER<=used<=storage.len(),
        ready ==> status==0 && used==RESPONSE_HEADER+wire::RESPONSE_BYTES &&
            qwen::request_for(user,guest_request) && qwen::request_for(user,local_request) &&
            wire::genuine(weights,guest_request,padded_response::body(storage,used),guest_cancel),
        ready && owner::run(before).registered.is_some() ==>
            wire::genuine(weights,local_request,owner::run(before).registered.unwrap().1,local_cancel),
    ensures ({
        let frozen=owner::joined_record(owner::run(before.push(owner::Step::Cutoff(q,ticket))+later),true);
        let taken=slot::run(cuts,frozen).input;
        let input=sidecar_input(Some((stamp,ready)),Some(stamp),false,true,taken);
        let genuine_text=authorized(storage,used,status,ready);
        let cover=qwen::render(input);
        &&& input.is_some()==(!ready || taken.is_some())
        &&& !ready ==> genuine_text.is_none() && cover.is_none() && input==Some(sentinel())
        &&& ready && taken.is_none() ==> cover.is_none()
        &&& ready && taken.is_some() ==> (
            (guest_cancel==local_cancel ==> input==Some(padded_response::body(storage,used))) &&
            ((genuine_text!=cover)==(guest_cancel!=local_cancel &&
                (if guest_cancel {cover.is_some()} else {genuine_text.is_some()}))))
    })
{
    let frozen=owner::joined_record(owner::run(before.push(owner::Step::Cutoff(q,ticket))+later),true);
    let taken=slot::run(cuts,frozen).input;
    cover_sidecar(before,q,ticket,later,cuts,Some((stamp,ready)),Some(stamp),false,true);
    if ready && taken.is_some() {
        slot::frozen_input(before,q,ticket,later,cuts);
        let guest=padded_response::body(storage,used);
        let local=taken.unwrap();
        qwen::implements(weights,user,guest_request,guest,guest_cancel);
        qwen::implements(weights,user,local_request,local,local_cancel);
        assert(wire::genuine(weights,guest_request,local,local_cancel));
        qwen::independent_cancellation(weights,user,guest_request,guest,local,guest_cancel,local_cancel);
    }
}
}

verus! {
// A checkpoint can suppress either result independently, even when both
// evaluators would have produced the same successful empty answer.
pub proof fn released_text(weights:Seq<f32>,user:Seq<u8>,gr:Seq<u8>,cr:Seq<u8>,
    guest:Option<Seq<u8>>,cover:Option<Seq<u8>>,g_stop:bool,c_stop:bool)
    requires guest matches Some(rec) ==> qwen::request_for(user,gr) && wire::genuine(weights,gr,rec,g_stop),
        cover matches Some(rec) ==> qwen::request_for(user,cr) && wire::genuine(weights,cr,rec,c_stop),
    ensures ({
        let gt=qwen::render(guest);
        let ct=qwen::render(cover);
        &&& (gt!=ct)==((guest.is_none() && ct.is_some()) || (cover.is_none() && gt.is_some()) ||
            (guest.is_some() && cover.is_some() && g_stop!=c_stop &&
                (if g_stop {ct.is_some()} else {gt.is_some()})))
    })
{
    if let (Some(g),Some(c))=(guest,cover) {
        qwen::implements(weights,user,gr,g,g_stop);
        qwen::implements(weights,user,cr,c,c_stop);
        assert(wire::genuine(weights,gr,c,c_stop));
        qwen::independent_cancellation(weights,user,gr,g,c,g_stop,c_stop);
    }
}

// The externally returned prefixes may stop at independent byte counts.
pub proof fn released_prefixes(weights:Seq<f32>,user:Seq<u8>,gr:Seq<u8>,cr:Seq<u8>,
    guest:Option<Seq<u8>>,cover:Option<Seq<u8>>,g_stop:bool,c_stop:bool,gn:nat,cn:nat)
    requires guest matches Some(rec) ==> qwen::request_for(user,gr) && wire::genuine(weights,gr,rec,g_stop),
        cover matches Some(rec) ==> qwen::request_for(user,cr) && wire::genuine(weights,cr,rec,c_stop),
        gn<=reads::body(guest).len(),cn<=reads::body(cover).len(),
    ensures ({
        let gb=reads::body(guest).take(gn as int);
        let cb=reads::body(cover).take(cn as int);
        &&& (gb==cb)==(gn==cn)
        &&& gn<=cn ==> gb.is_prefix_of(cb)
        &&& cn<=gn ==> cb.is_prefix_of(gb)
    })
{
    released_text(weights,user,gr,cr,guest,cover,g_stop,c_stop);
    if gn>0 && cn>0 {
        assert(guest.is_some() && cover.is_some() && !g_stop && !c_stop);
        assert(reads::body(guest)==reads::body(cover));
    }
    let gb=reads::body(guest).take(gn as int);
    let cb=reads::body(cover).take(cn as int);
    assert(gb.len()==gn && cb.len()==cn);
    if gn==cn {assert(gb =~= cb);}
    if gn<=cn {assert(gb =~= cb.subrange(0,gn as int));}
    if cn<=gn {assert(cb =~= gb.subrange(0,cn as int));}
}

pub proof fn released_reader_prefixes<L,R>(weights:Seq<f32>,user:Seq<u8>,gr:Seq<u8>,cr:Seq<u8>,
    guest:Option<Seq<u8>>,cover:Option<Seq<u8>>,g_stop:bool,c_stop:bool,
    left:Seq<reads::Tick<L>>,right:Seq<reads::Tick<R>>)
    requires guest matches Some(rec) ==> qwen::request_for(user,gr) && wire::genuine(weights,gr,rec,g_stop),
        cover matches Some(rec) ==> qwen::request_for(user,cr) && wire::genuine(weights,cr,rec,c_stop),
    ensures ({
        let a=reads::run(left,guest);
        let b=reads::run(right,cover);
        let l=reads::collected(a.history);
        let r=reads::collected(b.history);
        &&& (l==r)==(l.len()==r.len())
        &&& l.len()<=r.len() ==> l.is_prefix_of(r)
        &&& r.len()<=l.len() ==> r.is_prefix_of(l)
    })
{
    reads::stopped_reads(left,guest);
    reads::stopped_reads(right,cover);
    released_prefixes(weights,user,gr,cr,guest,cover,g_stop,c_stop,
        reads::run(left,guest).seen.len(),reads::run(right,cover).seen.len());
}

// Completed checkpoint sampling and a delivered owner ticket. The two
// encrypted responses and both publication times may be different.
pub proof fn paired_checkpoint(g:ex::Exchange,c:ex::Exchange,gs:Seq<u8>,cs:Seq<u8>,
    gt:Option<u64>,ct:Option<u64>,gd:u64,cd:u64,before:Seq<owner::Step>,q:int,later:Seq<owner::Step>,
    owner_decision:u8,g_join:bool,c_join:bool,weights:Seq<f32>,user:Seq<u8>,gr:Seq<u8>,cr:Seq<u8>,
    g_stop:bool,c_stop:bool)
    requires !(g.path is Before), !(c.path is Before), q>=0, owner::run(before).bit.is_none(),
        c.admitted ==> owner_decision==1,
        g.path matches ex::Path::Read(r) ==> r.candidate.is_some()==ex::eligible(g.admitted,r.read,gs),
        c.path matches ex::Path::Read(r) ==> r.candidate.is_some()==ex::eligible(c.admitted,r.read,cs),
    ensures ({
        let gc=ex::checkpoint(ex::Role::Genuine,g,gt,gd,ex::Progress::Done,ex::Ticket::Pending,g_join,None);
        let lc=ex::checkpoint(ex::Role::Cover(owner_decision),c,ct,cd,ex::Progress::Done,ex::Ticket::Pending,false,None).local;
        let owned=owner::run(before.push(owner::Step::Cutoff(q,lc))+later);
        let cc=ex::checkpoint(ex::Role::Cover(owner_decision),c,ct,cd,ex::Progress::Done,
            ex::Ticket::Byte(owned.bit.unwrap() as u8),c_join,owner::joined_record(owned,true));
        let guest_on=(gt matches Some(t) && t<gd) &&
            (g.path matches ex::Path::Read(r) && ex::eligible(g.admitted,r.read,gs));
        let cover_on=(ct matches Some(t) && t<cd) &&
            (c.path matches ex::Path::Read(r) && ex::eligible(c.admitted,r.read,cs));
        let prepared=owner::run(before).registered.is_some();
        let gt_text=qwen::render(gc.private);
        let ct_text=qwen::render(cc.private);
        &&& ((gc.private matches Some(rec) ==> qwen::request_for(user,gr) && wire::genuine(weights,gr,rec,g_stop)) &&
             (cc.private matches Some(rec) ==> qwen::request_for(user,cr) && wire::genuine(weights,cr,rec,c_stop)))
            ==> ((gt_text!=ct_text)==(
                (!(guest_on && g_join) && ct_text.is_some()) ||
                (!(cover_on && prepared && c_join) && gt_text.is_some()) ||
                (guest_on && g_join && cover_on && prepared && c_join && g_stop!=c_stop &&
                    (if g_stop {ct_text.is_some()} else {gt_text.is_some()}))))
        &&& gc.latch==ex::Latch::Value(guest_on)
        &&& cc.latch==ex::Latch::Value(cover_on && prepared)
        &&& (gc.latch!=cc.latch)==((guest_on && !cover_on) ||
                (guest_on && cover_on && !prepared) || (!guest_on && cover_on && prepared))
        &&& owner_decision!=1 ==> !cover_on && cc.latch==ex::Latch::Value(false)
        &&& cc.private.is_some()==(c_join && cover_on && prepared)
        &&& cc.private.is_some() ==> cc.private==Some(owner::run(before).registered.unwrap().1)
        &&& gc.private.is_some()==(g_join && guest_on)
        &&& !g.admitted && !c.admitted ==> gc.latch==cc.latch && gc.private.is_none() && cc.private.is_none()
    })
{
    let lc=ex::checkpoint(ex::Role::Cover(owner_decision),c,ct,cd,ex::Progress::Done,ex::Ticket::Pending,false,None).local;
    owner::frozen_release(before,q,lc,later,true);
    let gc=ex::checkpoint(ex::Role::Genuine,g,gt,gd,ex::Progress::Done,ex::Ticket::Pending,g_join,None);
    let owned=owner::run(before.push(owner::Step::Cutoff(q,lc))+later);
    let cc=ex::checkpoint(ex::Role::Cover(owner_decision),c,ct,cd,ex::Progress::Done,
        ex::Ticket::Byte(owned.bit.unwrap() as u8),c_join,owner::joined_record(owned,true));
    if (gc.private matches Some(rec) ==> qwen::request_for(user,gr) && wire::genuine(weights,gr,rec,g_stop)) &&
       (cc.private matches Some(rec) ==> qwen::request_for(user,cr) && wire::genuine(weights,cr,rec,c_stop)) {
        released_text(weights,user,gr,cr,gc.private,cc.private,g_stop,c_stop);
    }
}

}

verus! {
// Direct instructions in the pinned release_response caller, with each call
// instruction counted once. The prefix ends at a loop head or final RET.
pub enum WriteStop { NoDescriptor, AtCursor, Success, Zero, Error }
pub struct WritePrefix {
    pub stop:WriteStop, pub sent:nat, pub positive:nat, pub retries:nat, pub instructions:nat,
}

pub open spec fn writer_start(length:nat,opened:bool)->WritePrefix {
    if !opened {WritePrefix{stop:WriteStop::NoDescriptor,sent:0,positive:0,retries:0,instructions:27}}
    else if length==0 {WritePrefix{stop:WriteStop::Success,sent:0,positive:0,retries:0,instructions:32}}
    else {WritePrefix{stop:WriteStop::AtCursor,sent:0,positive:0,retries:0,instructions:25}}
}

// A sink may only return at most the requested suffix length. Once the
// writer has returned, later supplied events have no effect.
pub open spec fn allowed_write(s:WritePrefix,length:nat,reply:stdout::WriteStep<()>)->bool {
    s.stop is AtCursor ==> (reply matches stdout::WriteStep::Bytes(n) ==> s.sent+n<=length)
}

pub open spec fn writer_step(s:WritePrefix,length:nat,reply:stdout::WriteStep<()>)->WritePrefix {
    if !(s.stop is AtCursor) {s} else {
        match reply {
            stdout::WriteStep::Interrupted=>WritePrefix{retries:s.retries+1,instructions:s.instructions+11,..s},
            stdout::WriteStep::Error(_)=>WritePrefix{stop:WriteStop::Error,instructions:s.instructions+21,..s},
            stdout::WriteStep::Bytes(n)=>if n==0 {
                WritePrefix{stop:WriteStop::Zero,instructions:s.instructions+19,..s}
            } else if s.sent+n==length {
                WritePrefix{stop:WriteStop::Success,sent:s.sent+(n as nat),positive:s.positive+1,instructions:s.instructions+23,..s}
            } else {
                WritePrefix{sent:s.sent+(n as nat),positive:s.positive+1,instructions:s.instructions+12,..s}
            },
        }
    }
}

pub open spec fn writer_prefix(length:nat,opened:bool,events:Seq<stdout::WriteStep<()>>)->WritePrefix
    decreases events.len(),
{
    if events.len()==0 {writer_start(length,opened)} else {
        writer_step(writer_prefix(length,opened,events.drop_last()),length,events.last())
    }
}

pub open spec fn ordinary_writes(length:nat,opened:bool,events:Seq<stdout::WriteStep<()>>)->bool
    decreases events.len(),
{
    events.len()==0 || (ordinary_writes(length,opened,events.drop_last()) &&
        allowed_write(writer_prefix(length,opened,events.drop_last()),length,events.last()))
}

pub open spec fn writer_base(stop:WriteStop,length:nat)->nat {
    match stop {WriteStop::NoDescriptor=>27,WriteStop::AtCursor=>25,WriteStop::Success=>if length==0 {32} else {36},
                WriteStop::Zero=>44,WriteStop::Error=>46}
}

pub proof fn writer_prefix_cost(length:nat,opened:bool,events:Seq<stdout::WriteStep<()>>)
    requires ordinary_writes(length,opened,events),
    ensures ({
        let s=writer_prefix(length,opened,events);
        &&& s.sent<=length && s.positive<=s.sent
        &&& (s.stop is NoDescriptor)==!opened
        &&& (s.stop is Success)==(opened && s.sent==length)
        &&& s.instructions==writer_base(s.stop,length)+12*s.positive+11*s.retries
    }),
    decreases events.len(),
{
    if events.len()>0 {
        writer_prefix_cost(length,opened,events.drop_last());
        let prev=writer_prefix(length,opened,events.drop_last());
        if prev.stop is AtCursor {
            match events.last() {stdout::WriteStep::Bytes(n)=>{},stdout::WriteStep::Interrupted=>{},stdout::WriteStep::Error(_)=>{}}
        }
    }
}

// Apply the cursor law only on the actual authorized branch. Empty answers
// enter the writer; absence of an answer skips it completely.
pub open spec fn joined_writer(storage:Seq<u8>,used:usize,status:u8,ready:bool,opened:bool,
    events:Seq<stdout::WriteStep<()>>)->Option<(WritePrefix,Seq<u8>)> {
    match authorized(storage,used,status,ready) {
        None=>None,
        Some(bytes)=>{
            let s=writer_prefix(bytes.len(),opened,events);
            Some((s,bytes.take(s.sent as int)))
        },
    }
}

pub proof fn joined_writer_cost(storage:Seq<u8>,used:usize,status:u8,ready:bool,opened:bool,
    events:Seq<stdout::WriteStep<()>>)
    requires authorized(storage,used,status,ready) matches Some(bytes) ==> ordinary_writes(bytes.len(),opened,events),
    ensures ({
        let out=joined_writer(storage,used,status,ready,opened,events);
        let bytes=authorized(storage,used,status,ready);
        &&& out.is_some()==bytes.is_some()
        &&& out matches Some((s,prefix)) ==> {
            &&& prefix.is_prefix_of(bytes.unwrap()) && prefix.len()==s.sent
            &&& s.stop is Success ==> prefix==bytes.unwrap()
            &&& s.instructions==writer_base(s.stop,bytes.unwrap().len())+12*s.positive+11*s.retries
        }
    }),
{
    if let Some(bytes)=authorized(storage,used,status,ready) {
        writer_prefix_cost(bytes.len(),opened,events);
        let s=writer_prefix(bytes.len(),opened,events);
        assert(bytes.take(s.sent as int) =~= bytes.subrange(0,s.sent as int));
        if s.sent==bytes.len() { assert(bytes.take(s.sent as int) =~= bytes); }
    }
}
}

verus! {
// Three direct syscall paths and the ordinary non-cancelled architecture
// helper return. Counts include the sink, File::write and libc user code.
pub enum WriteRoute { SingleThread, FirstFlag, SecondFlag, CancellationCheck }
pub open spec fn data_write_cost(route:WriteRoute)->nat {
    match route {WriteRoute::SingleThread=>62,WriteRoute::FirstFlag=>64,
        WriteRoute::SecondFlag=>66,WriteRoute::CancellationCheck=>93}
}

pub open spec fn chunk_bytes(chunks:Seq<usize>)->nat
    decreases chunks.len(),
{
    if chunks.len()==0 {0} else {chunk_bytes(chunks.drop_last())+(chunks.last() as nat)}
}

pub open spec fn chunk_steps(chunks:Seq<usize>)->Seq<stdout::WriteStep<()>>
    decreases chunks.len(),
{
    if chunks.len()==0 {Seq::empty()} else {chunk_steps(chunks.drop_last()).push(stdout::WriteStep::Bytes(chunks.last()))}
}

pub open spec fn route_work(routes:Seq<WriteRoute>)->nat
    decreases routes.len(),
{
    if routes.len()==0 {0} else {route_work(routes.drop_last())+data_write_cost(routes.last())}
}

pub proof fn positive_prefix(length:nat,chunks:Seq<usize>)
    requires chunk_bytes(chunks)<=length, forall|i:int| 0<=i<chunks.len() ==> #[trigger] chunks[i]>0,
    ensures ({
        let events=chunk_steps(chunks);
        let s=writer_prefix(length,true,events);
        &&& ordinary_writes(length,true,events)
        &&& s.sent==chunk_bytes(chunks) && s.positive==chunks.len() && s.retries==0
        &&& (s.stop is Success)==(s.sent==length)
        &&& (s.stop is AtCursor)==(s.sent<length)
    }),
    decreases chunks.len(),
{
    if chunks.len()>0 {
        let rest=chunks.drop_last();
        assert forall|i:int| 0<=i<rest.len() implies #[trigger] rest[i]>0 by {assert(rest[i]==chunks[i]);}
        assert(chunks.last()>0);
        positive_prefix(length,rest);
        let events=chunk_steps(chunks);
        assert(events.drop_last() =~= chunk_steps(rest));
    }
}

// For ordinary positive writes, compute the direct writer plus the entire
// data-write callees. stdout lookup, descriptor duplication, and close are
// counted as call instructions only. Kernel execution is outside this sum.
pub open spec fn completed_chunk_work(chunks:Seq<usize>,routes:Seq<WriteRoute>)->nat {
    writer_prefix(chunk_bytes(chunks),true,chunk_steps(chunks)).instructions + route_work(routes)
}

pub proof fn route_work_bounds(routes:Seq<WriteRoute>)
    ensures 62*routes.len()<=route_work(routes)<=93*routes.len(),
    decreases routes.len(),
{
    if routes.len()>0 {route_work_bounds(routes.drop_last());}
}

pub proof fn completed_chunk_cost(chunks:Seq<usize>,routes:Seq<WriteRoute>)
    requires chunks.len()==routes.len(), forall|i:int| 0<=i<chunks.len() ==> #[trigger] chunks[i]>0,
    ensures completed_chunk_work(chunks,routes)==
        (if chunks.len()==0 {32nat} else {36nat})+12*chunks.len()+route_work(routes),
        chunks.len()>0 ==> 36+74*chunks.len()<=completed_chunk_work(chunks,routes)<=36+105*chunk_bytes(chunks),
        chunks.len()==1 ==> 110<=completed_chunk_work(chunks,routes)<=141,
{
    let n=chunk_bytes(chunks);
    route_work_bounds(routes);
    positive_prefix(n,chunks);
    writer_prefix_cost(n,true,chunk_steps(chunks));
    if chunks.len()>0 { assert(chunks.last()>0); }
}

pub proof fn paired_chunk_cost(a:Seq<usize>,b:Seq<usize>,routes:Seq<WriteRoute>)
    requires a.len()==routes.len(),b.len()==routes.len(),
        forall|i:int| 0<=i<a.len() ==> #[trigger] a[i]>0,
        forall|i:int| 0<=i<b.len() ==> #[trigger] b[i]>0,
    ensures completed_chunk_work(a,routes)==completed_chunk_work(b,routes),
{
    completed_chunk_cost(a,routes);
    completed_chunk_cost(b,routes);
}
}

verus! {
// x86 direct framed writer. A positive return commits exactly that prefix
// of the offered suffix. All observations and instruction counts here end
// at a loop head or return; the kernel can expose an in-flight copy earlier.
pub struct FrameWriter {
    pub open:bool,pub emitted:Seq<u8>,pub shorts:nat,pub interrupted:nat,pub insns:nat,
}
pub open spec fn frame_writer(frame:Seq<u8>,outcomes:Seq<int>)->FrameWriter decreases outcomes.len() {
    if outcomes.len()==0 {
        FrameWriter{open:true,emitted:seq![],shorts:0,interrupted:0,insns:1}
    } else {
        let p=frame_writer(frame,outcomes.drop_last());
        let n=outcomes.last();let pos=p.emitted.len() as int;
        if !p.open {p} else if n== -4 {
            FrameWriter{interrupted:p.interrupted+1,insns:p.insns+6,..p}
        } else if 0<n<=17-pos {
            let bytes=p.emitted+frame.subrange(pos,pos+n);
            if pos+n==17 {FrameWriter{open:false,emitted:bytes,insns:p.insns+6,..p}}
            else {FrameWriter{emitted:bytes,shorts:p.shorts+1,insns:p.insns+12,..p}}
        } else {
            FrameWriter{open:false,insns:p.insns+if n<=0 {9nat} else {12nat},..p}
        }
    }
}

// Out-of-range positive outcomes have no Linux copy interpretation. The cost
// of the assembly rejection is modeled above; stream semantics require
// actual writes to have copied no more bytes than offered.
pub open spec fn bounded_frame_returns(frame:Seq<u8>,outcomes:Seq<int>)->bool decreases outcomes.len() {
    if outcomes.len()==0 {true} else {
        let p=frame_writer(frame,outcomes.drop_last());
        bounded_frame_returns(frame,outcomes.drop_last()) &&
            (p.open ==> outcomes.last()<=17-p.emitted.len())
    }
}
pub proof fn frame_writer_prefix(frame:Seq<u8>,outcomes:Seq<int>)
    requires frame.len()==17,bounded_frame_returns(frame,outcomes),
    ensures ({
        let s=frame_writer(frame,outcomes);let n=s.emitted.len();
        &&& n<=17 && s.emitted==frame.take(n as int)
        &&& s.open ==> n<17
        &&& s.shorts<=n && s.insns==12*s.shorts+6*s.interrupted+
            (if s.open {1nat} else if n==17 {7nat} else {10nat})
    }),
    decreases outcomes.len(),
{
    if outcomes.len()>0 {
        let prior=outcomes.drop_last();frame_writer_prefix(frame,prior);
        let p=frame_writer(frame,prior);let i=p.emitted.len() as int;let n=outcomes.last();
        if p.open && 0<n<=17-i {
            assert(p.emitted+frame.subrange(i,i+n) =~= frame.take(i+n));
        }
    }
}
pub fn direct_frame_stop(storage:&[u8],used:usize,status:u8,ready:bool,
    Ghost(outcomes):Ghost<Seq<int>>, Ghost(inflight):Ghost<nat>)->(frame:[u8;17])
    requires RESPONSE_HEADER<=used<=storage.len(),
    ensures ({
        let s=frame_writer(frame@,outcomes);let n=s.emitted.len();
        bounded_frame_returns(frame@,outcomes) && n+inflight<=17 && (s.open || inflight==0) ==> {
            let visible=s.emitted+frame@.subrange(n as int,(n+inflight) as int);
            let selected=gated_frame(visible);
            &&& selected.is_some()==(n+inflight==17)
            &&& (match selected {Some(r)=>sealed_reader::text(r),None=>None})==
                if n+inflight==17 {authorized(storage@,used,status,ready)} else {None}
        }
    }),
{
    let frame=genuine_frame(storage,used,status,ready);
    proof {
        if bounded_frame_returns(frame@,outcomes) {
            frame_writer_prefix(frame@,outcomes);
            let s=frame_writer(frame@,outcomes);let n=s.emitted.len();
            if n+inflight<=17 {
                assert(s.emitted+frame@.subrange(n as int,(n+inflight) as int) =~= frame@.take((n+inflight) as int));
            }
        }
    }
    frame
}

}

verus! {
// From the same buffer base, fd and kernel returns the loop requests the
// same suffix address and width for any two frame values. A terminal stop
// never issues a subsequent syscall.
pub open spec fn frame_demand(base:nat,s:FrameWriter)->Option<(nat,nat)> {
    if s.open {Some((base+s.emitted.len(),(17-s.emitted.len()) as nat))} else {None}
}
pub proof fn direct_frame_schedule(a:Seq<u8>,b:Seq<u8>,events:Seq<int>,base:nat)
    requires a.len()==17,b.len()==17,
    ensures ({
        let x=frame_writer(a,events);let y=frame_writer(b,events);
        &&& x.open==y.open && x.emitted.len()==y.emitted.len()
        &&& x.shorts==y.shorts && x.interrupted==y.interrupted && x.insns==y.insns
        &&& frame_demand(base,x)==frame_demand(base,y)
        &&& bounded_frame_returns(a,events)==bounded_frame_returns(b,events)
        &&& x.emitted.len()<=17 && (x.open ==> x.emitted.len()<17)
    }),
    decreases events.len(),
{
    if events.len()>0 {
        let p=events.drop_last();
        direct_frame_schedule(a,b,p,base);
    }
}

}
