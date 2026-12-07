//! Compose the enrolled framed client read with a reached, addressed cutoff.
use crate::readiness_checkpoint::{Checkpoint,receipt_opportunity};
use confined_boundary::client::{PaddedAwaiting,ReadResult};
use confined_boundary::effects::{extension,frame,Hash,Io};
use confined_boundary::noise_nk::Primitives;
use confined_inference::v3_wire;
use vstd::prelude::*;

verus! {
// completed_at is the local worker's registration timestamp after the
// protocol returns. The slot and transport capability belong to one epoch.
// This composition handles workers that have returned by the observation;
// the native latch separately serializes a still-running worker with it.
pub fn completed_worker<P:Primitives,I:Io,H:Hash>(
    awaiting:PaddedAwaiting<P>,io:&mut I,wire:&mut[u8;50],scratch:&mut[u8],dest:&mut[u8],
    slot:&mut Checkpoint,completed_at:u64,observed_at:u64)
    -> (out:(Option<bool>,Option<[u8;v3_wire::RESPONSE_BYTES]>))
    requires awaiting.valid(),
        completed_at<=observed_at,
    ensures final(slot).consumed()==(old(slot).consumed() || observed_at>=old(slot).cut()),
        final(slot).cut()==old(slot).cut(),final(slot).pending()==old(slot).pending(),
        observed_at<old(slot).cut() ==> out==(None,None),
        out.0==Some(true) ==> {
            let body=final(wire)@.skip(4);
            &&& completed_at<old(slot).cut()
            &&& out.1.is_some() && out.1==old(slot).pending()
            &&& final(io).received()==old(io).received()+final(wire)@
            &&& final(io).received().len()==old(io).received().len()+50
            &&& final(io).observed()==old(io).observed()+frame(H::digest(body)@)
            &&& P::open_model(awaiting.transport().receive_key(),0,Seq::empty(),body).is_some()
        },
        extension(old(io).observed(),final(io).observed(),frame(H::digest(final(wire)@.skip(4))@)),
        final(io).observed().len()<=old(io).observed().len()+36,
        final(io).received().len()<old(io).received().len()+50 ==> final(io).observed()==old(io).observed(),
        final(io).observed().len()<old(io).observed().len()+36 ==> out==
            (if old(slot).consumed() || observed_at<old(slot).cut() {None} else {Some(false)},None),
        final(io).received().len()<old(io).received().len()+50 ==> out.1.is_none() && out.0!=Some(true),
        completed_at>=old(slot).cut() ==> out.1.is_none() && out.0!=Some(true),
{
    let ghost prior=io.received();
    let ghost sent=io.observed();
    let r=awaiting.read_and_deliver::<I,H>(io,wire,scratch,dest);
    proof {
        let receipt=frame(H::digest(wire@.skip(4))@);
        assert(receipt.len()==36);
        if r is Stopped || r is WrongCapacity {
            assert(io.observed() =~= sent+receipt.take(0));
            assert(exists|n:int| 0<=n<=receipt.len() && io.observed()==sent+receipt.take(n));
        }
        assert(extension(sent,io.observed(),receipt));
        let n=choose|n:int| 0<=n<=receipt.len() && io.observed()==sent+receipt.take(n);
        assert(io.observed().len()==sent.len()+n);
        if r is Delivered {
            assert(io.received()==prior+wire@);
            assert(wire@.len()==50);
            assert(io.received().len()==prior.len()+50);
            assert(P::open_model(awaiting.transport().receive_key(),0,Seq::empty(),wire@.skip(4)).is_some());
        }
    }
    let ticket=match r {ReadResult::Delivered(_,_)=>Some(completed_at), _=>None};
    receipt_opportunity(slot,ticket,observed_at)
}
}

// Join the strict response-reader export to the actual checkpoint operation.
// Counts describe local socket acceptance during this call. Registration
// and observation are distinct events, even when the writer has returned.
verus! {
pub open spec fn response_slot_available<P:date_boundary::noise_nk::Primitives>(
    awaiting:date_boundary::client::PaddedAwaiting<P>)->bool {
    awaiting.approval().max_response==16 && !awaiting.transport().failed()
        && !awaiting.transport().receive_used()
}

pub fn counted_worker<P:date_boundary::noise_nk::Primitives,
    I:date_boundary::effects::Io,H:date_boundary::effects::Hash>(
    awaiting:date_boundary::client::PaddedAwaiting<P>,io:&mut I,wire:&mut[u8;50],
    scratch:&mut[u8],dest:&mut[u8],slot:&mut Checkpoint,completed_at:u64,observed_at:u64)
    -> (out:(Option<bool>,Option<[u8;v3_wire::RESPONSE_BYTES]>))
    requires awaiting.valid(),
        completed_at<=observed_at,
    ensures final(slot).consumed()==(old(slot).consumed() || observed_at>=old(slot).cut()),
        final(slot).cut()==old(slot).cut(),final(slot).pending()==old(slot).pending(),
        observed_at<old(slot).cut() ==> out==(None,None),
        out.0.is_some()==(!old(slot).consumed() && observed_at>=old(slot).cut()),out.1.is_some()==(out.0==Some(true)),
        !response_slot_available(awaiting) ==> out.1.is_none() && final(io).observed()==old(io).observed(),
        out.1.is_some() ==> out.1==old(slot).pending() && completed_at<old(slot).cut()
            && final(io).observed().len()==old(io).observed().len()+36,
        I::complete_by_count() ==> out==if old(slot).consumed() || observed_at<old(slot).cut() {(None,None)} else {
            let ready=final(io).observed().len()==old(io).observed().len()+36
                && completed_at<old(slot).cut() && old(slot).pending().is_some();
            (Some(ready),if ready {old(slot).pending()} else {None})
        },
{
    let mut attempt=Ghost(None);
    let result=awaiting.read_and_deliver::<I,H>(io,wire,scratch,dest,&mut attempt);
    let ticket=match result {
        date_boundary::client::ReadResult::Delivered(_,_)=>Some(completed_at), _=>None
    };
    receipt_opportunity(slot,ticket,observed_at)
}
}

use crate::{checkpoint_queue::Queue,public_dispatcher as dispatch,readiness_checkpoint::qualifying};

verus! {
// An ordinary registration opportunity includes the worker reaching the
// protected critical section with a usable clock. Its time remains explicit.
pub open spec fn genuine_slot(r:date_boundary::client::ReadResult,dest:Seq<u8>,
    at:Option<nat>,cut:nat)->bool {
    r matches date_boundary::client::ReadResult::Delivered(code,n)
        && code==0 && n==26 && qualifying(dest.subrange(10,26))
        && crate::receipt_delivery::on_time(at,cut)
}

pub proof fn genuine_record_slot(weights:Seq<f32>,request:Seq<u8>,dest:Seq<u8>,stopped:bool,
    at:Option<nat>,cut:nat)
    requires weights.len()>=155582464, dest.len()>=26,
        v3_wire::genuine(weights,request,dest.subrange(10,26),stopped),
    ensures genuine_slot(date_boundary::client::ReadResult::Delivered(0,26),dest,at,cut)
        ==crate::receipt_delivery::on_time(at,cut),
{
    crate::readiness_checkpoint::genuine_qualifies(weights,request,dest.subrange(10,26),stopped);
}

pub fn genuine_response_cut<P:date_boundary::noise_nk::Primitives,
    I:date_boundary::effects::Io,H:date_boundary::effects::Hash>(
    awaiting:date_boundary::client::PaddedAwaiting<P>,io:&mut I,wire:&mut[u8;50],scratch:&mut[u8],dest:&mut[u8],
    Ghost(at):Ghost<Option<nat>>,
    Ghost(cut):Ghost<nat>,Ghost(gate):Ghost<nat>,Ghost(q):Ghost<Queue>,Ghost(p):Ghost<dispatch::Phase>,
    Ghost(op):Ghost<Option<dispatch::Opportunity>>)->(out:date_boundary::client::ReadResult)
    requires awaiting.valid(),
    ensures ({
        let raw=P::open_model(awaiting.transport().receive_key(),0,Seq::empty(),final(wire)@.skip(4)).unwrap();
        let delivered=out is Delivered;
        let candidate=delivered && 256*(raw[2] as int)+raw[3] as int==26
            && raw[13]==0 && qualifying(raw.subrange(14,30));
        let slot=genuine_slot(out,final(dest)@,at,cut);
        let receipt=if delivered {at} else {None};
        let actual=dispatch::Phase{receipt,record:if candidate {at} else {None},..p};
        let frozen=dispatch::Phase{record:if slot {at} else {None},..actual};
        &&& !response_slot_available(awaiting) ==>
            !delivered && final(io).observed()==old(io).observed()
        &&& delivered ==> final(io).observed().len()==old(io).observed().len()+36
        &&& I::complete_by_count() ==> (delivered==(final(io).observed().len()==old(io).observed().len()+36))
        &&& slot==(candidate && crate::receipt_delivery::on_time(at,cut))
        &&& dispatch::leak(actual,cut)==(if p.reached {Some(slot)} else {None})
        &&& !p.reached ==> dispatch::view(q,actual,cut,gate,op)==(None,match op {Some(o)=>Some(o.wake),None=>None},None,q)
        &&& dispatch::view(q,actual,cut,gate,op)==dispatch::view(q,frozen,cut,gate,op)
    }),
{
    let mut attempt=Ghost(None);
    let out=awaiting.read_and_deliver::<I,H>(io,wire,scratch,dest,&mut attempt);
    proof {
        if let date_boundary::client::ReadResult::Delivered(code,n)=out {
            let raw=P::open_model(awaiting.transport().receive_key(),0,Seq::empty(),wire@.skip(4)).unwrap();
            if n==26 {
                assert(dest@.take(26)==raw.subrange(4,30));
                assert forall|i:int| 0<=i<16 implies #[trigger] dest@.subrange(10,26)[i]==raw.subrange(14,30)[i] by {
                    assert(dest@.take(26)[10+i]==raw.subrange(4,30)[10+i]);
                }
                assert(dest@.subrange(10,26) =~= raw.subrange(14,30));
                assert(dest@[9]==raw[13]);
            }
        }
    }
    out
}
}

verus! {
// Reconstruct registration only after an attributed receiver observation.
// The public grant and worker exit independently bound any registration.
pub proof fn observed_genuine_registration(r:date_boundary::client::ReadResult,dest:Seq<u8>,
    at:Option<nat>,cut:nat,floor:nat,end:nat,
    driver:spec_fn(nat,Queue)->(nat,crate::checkpoint_queue::Step),steps:nat,
    begin:nat,enqueued:nat,dequeued:nat,returned:nat)
    requires at matches Some(t) ==> floor<=t<=end,
    ensures ({
        let initial=Queue{pending:Seq::empty(),received:Seq::empty(),sent:false,stopped:false};
        let queue=crate::checkpoint_queue::run(initial,genuine_slot(r,dest,at,cut),driver,steps);
        match crate::atomic_receiver_game::receive(queue,begin,enqueued,dequeued,returned) {
            Some((_,obs)) if obs.value==1 => {
                &&& at matches Some(t) && floor<=t<=end && t<cut
                &&& r matches date_boundary::client::ReadResult::Delivered(code,n)
                    && code==0 && n==26 && qualifying(dest.subrange(10,26))
            },
            Some((_,obs)) if obs.value==0 && end<cut =>
                (r matches date_boundary::client::ReadResult::Delivered(code,n)
                    && code==0 && n==26 && qualifying(dest.subrange(10,26))) ==> at.is_none(),
            _=>true,
        }
    }),
{
    let initial=Queue{pending:Seq::empty(),received:Seq::empty(),sent:false,stopped:false};
    let bit=genuine_slot(r,dest,at,cut);
    assert(crate::checkpoint_queue::sound(initial,bit)) by {
        reveal_with_fuel(Seq::filter,2);
    }
    crate::checkpoint_queue::stopped_prefix(initial,bit,driver,steps);
    let queue=crate::checkpoint_queue::run(initial,bit,driver,steps);
    if queue.pending.len()>0 {
        if let crate::checkpoint_queue::Item::Notification(b)=queue.pending.first() {
            crate::atomic_receiver_game::head(queue,bit,b);
        }
    }
}
}

use crate::{mailbox_pipe::owner,atomic_receiver_game as receiver,checkpoint_queue as fifo};
verus! {
// After successful preparation the unbuffered cover client has consumed its
// 65-byte preload and the prompt decision. A short return stream has no
// cutoff reply, even if the last earlier byte happened to be zero or one.
pub open spec fn checked_reply(byte:u8,local:bool)->Option<bool> {
    if byte<=if local {1u8} else {0u8} {Some(byte==1)} else {None}
}
pub open spec fn cover_reply(received:Seq<u8>,local:bool)->Option<bool> {
    if received.len()==67 {checked_reply(received[66],local)} else {None}
}

// After an accepted client read, the origin of the byte can remain unknown
// when inferring a positive LOCAL ticket. Owner occupancy needs provenance.
pub proof fn cover_client_observation(byte:u8,local:bool,
    driver:spec_fn(nat,Queue)->(nat,fifo::Step),steps:nat,
    begin:nat,enqueued:nat,dequeued:nat,returned:nat)
    ensures checked_reply(byte,local) matches Some(b) ==> ({
        let initial=Queue{pending:Seq::empty(),received:Seq::empty(),sent:false,stopped:false};
        let queue=fifo::run(initial,b,driver,steps);
        receiver::receive(queue,begin,enqueued,dequeued,returned) matches Some((_,obs)) ==> {
            &&& obs.value==byte
            &&& obs.value==1 ==> local
        }
    }),
{
    if let Some(b)=checked_reply(byte,local) {
        let initial=Queue{pending:Seq::empty(),received:Seq::empty(),sent:false,stopped:false};
        assert(fifo::sound(initial,b)) by {reveal_with_fuel(Seq::filter,2);}
        fifo::stopped_prefix(initial,b,driver,steps);
        let queue=fifo::run(initial,b,driver,steps);
        if queue.pending.len()>0 {
            if let fifo::Item::Notification(v)=queue.pending.first() {receiver::head(queue,b,v);}
        }
    }
}

pub proof fn observed_cover_exchange(prefix:Seq<owner::Step>,query:int,later:Seq<owner::Step>,
    cues:Seq<dispatch::OwnerByte>,local:bool,seen:Seq<u8>,preload:Seq<u8>,received:Seq<u8>,
    driver:spec_fn(nat,Queue)->(nat,fifo::Step),steps:nat,
    begin:nat,enqueued:nat,dequeued:nat,returned:nat)
    requires query>=0, owner::run(prefix).bit.is_none(),preload.len()==65,
        seen.is_prefix_of(dispatch::client_bytes(cues,local)),seen.len()>0,seen.last()<=1,
        received.is_prefix_of(preload+seq![1u8,receiver::wire(
            owner::run(prefix.push(owner::Step::Cutoff(query,seen.last()==1))+later).bit.unwrap())]),
    ensures ({
        let before=owner::run(prefix);
        let reply=cover_reply(received,local);
        &&& reply.is_some()==(received.len()==67)
        &&& reply matches Some(b) ==> b==(local && before.registered.is_some())
        &&& match reply {
            None=>true,
            Some(b)=>{
                let initial=Queue{pending:Seq::empty(),received:Seq::empty(),sent:false,stopped:false};
                let queue=fifo::run(initial,b,driver,steps);
                match receiver::receive(queue,begin,enqueued,dequeued,returned) {
                    Some((_,obs))=>{
                        &&& (obs.value==1)==(local && before.registered.is_some())
                        &&& obs.value==1 ==> before.sent && before.published
                            && owner::first_decision(prefix)==Some(true)
                            && owner::valid_candidate(before.registered.unwrap().0,before.registered.unwrap().1)
                    },None=>true,
                }
            }
        }
    }),
{
    dispatch::received_owner_ticket(cues,local,seen);
    owner::frozen_release(prefix,query,seen.last()==1,later,true);
    let after=owner::run(prefix.push(owner::Step::Cutoff(query,seen.last()==1))+later);
    let sent=preload+seq![1u8,receiver::wire(after.bit.unwrap())];
    if received.len()==67 {
        assert(received[66]==sent[66]);
        cover_client_observation(received[66],local,driver,steps,begin,enqueued,dequeued,returned);
    }
}
}

verus! {
// The one dispatcher already had its opportunity. Other actors may drain
// the socket, enqueue foreign traffic, or stop it. A later local send
// opportunity in the supplied schedule has no publisher.
pub open spec fn after_dispatch(q:Queue,bit:bool,driver:spec_fn(nat,Queue)->(nat,fifo::Step),steps:nat)
    ->Queue decreases steps {
    if steps==0 {q} else {
        let i=(steps-1) as nat;let prev=after_dispatch(q,bit,driver,i);
        let (cap,event)=driver(i,prev);
        if event is Send {prev} else {fifo::advance(prev,cap,bit,event)}
    }
}
proof fn after_dispatch_sound(q:Queue,bit:bool,driver:spec_fn(nat,Queue)->(nat,fifo::Step),steps:nat)
    requires fifo::sound(q,bit),
    ensures fifo::sound(after_dispatch(q,bit,driver,steps),bit),after_dispatch(q,bit,driver,steps).sent==q.sent,
    decreases steps,
{
    if steps>0 {
        let i=(steps-1) as nat;after_dispatch_sound(q,bit,driver,i);
        let prev=after_dispatch(q,bit,driver,i);let (cap,event)=driver(i,prev);
        fifo::preserve(prev,cap,bit,event);
    }
}

// On the enrolled single-sender FIFO a qualified receive replays the
// cutoff disclosure even if the sender stopped immediately after enqueue.
pub proof fn dispatcher_receiver_replay<O>(q:Queue,p:dispatch::Phase,cut:nat,gate:nat,op:Option<dispatch::Opportunity>,
    driver:spec_fn(nat,Queue)->(nat,fifo::Step),steps:nat,frame:crate::isolated_counts::Frame<crate::read_risk::Stamped<O>>,
    begin:nat,enqueued:nat,dequeued:nat,returned:nat)
    requires !q.sent,fifo::sound(q,dispatch::bit(p,cut)),
    ensures ({
        let v=dispatch::view(q,p,cut,gate,op);
        let later=after_dispatch(v.3,dispatch::bit(p,cut),driver,steps);
        let byte=match receiver::receive(later,begin,enqueued,dequeued,returned) {
            Some((_,obs))=>Some(obs.value==1),None=>None};
        let row=(frame,None,byte);
        &&& byte.is_some() ==> byte==v.0
        &&& crate::isolated_qwen::unpack_receiver(v.0,crate::isolated_qwen::pack_receiver(row))==(v.0,row)
    }),
{
    let bit=dispatch::bit(p,cut);
    let v=dispatch::view(q,p,cut,gate,op);
    if let Some(o)=op {fifo::preserve(q,o.capacity,bit,fifo::Step::Send);}
    after_dispatch_sound(v.3,bit,driver,steps);
    let later=after_dispatch(v.3,bit,driver,steps);
    if later.pending.len()>0 {
        if let fifo::Item::Notification(b)=later.pending.first() {receiver::head(later,bit,b);}
    }
}
}
