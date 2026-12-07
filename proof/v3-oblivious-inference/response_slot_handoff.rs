//! Genuine response registration and independent protected cover preparation at one cutoff.
use crate::{response_exchange as ex,response_preparation as response,read_authenticated_body as reader,
    receipt_delivery as timing,receipt_time_profile as clock,direct_preparation as prep,
    checked_slot_reads as reads,joined_slot_handoff as slot,staged_receipt_gate as gate,isolated_qwen as qwen};
use confined_inference::{decoder::Decoder,native_float,qwen3,v3_prompt};
use date_boundary::{client::{PaddedAwaiting,ReadResult},effects::{self,Io,Hash},handshake::Session,
    noise_nk::{Channel,Primitives}};
#[cfg(verus_keep_ghost)]
use date_boundary::composition::Transport;
use vstd::prelude::*;
use vstd::string::StringSliceAdditionalSpecFns;

verus! {

// Primitive correctness is needed on the single emitted response. The
// complementary receive key is supplied by the enrolled handshake and send.
pub open spec fn paired_operand<P:Primitives>(server:Channel<P>,client:PaddedAwaiting<P>,body:Seq<u8>)->bool {
    let m=response::plain(client.request_record(),body);let k=server.send_key();
    client.transport().receive_key()==k && P::open_model(k,0,Seq::empty(),
        P::seal_model(k,0,Seq::empty(),m))==Some(m)
}

pub struct Cutoff {pub deadline:nat,pub registered:Option<nat>,pub query:Option<nat>}
pub open spec fn reached(c:Cutoff)->bool {c.query matches Some(t) && t>=c.deadline}
pub open spec fn genuine(r:ReadResult,dest:Seq<u8>,c:Cutoff)->Option<Seq<u8>> {
    reader::released(r,dest,c.registered,c.deadline,reached(c))
}
// The cover worker's qualifying closure accepts every successful response.
// Its local ticket never authenticates the private evaluator's record.
pub open spec fn local(r:ReadResult,c:Cutoff)->bool {
    let h=date_boundary::records::RESPONSE_HEADER;
    (r matches ReadResult::Delivered(code,n) && code<=3 && n>=h && (code==0 || n==h))
        && timing::on_time(c.registered,c.deadline)
}
pub open spec fn direct(pre:Seq<prep::Cut>,record:Seq<u8>,r:ReadResult,c:Cutoff)->prep::State {
    let s=prep::run(pre,record);
    match c.query {Some(t)=>prep::step(s,prep::Cut::Ticket{at:t-c.deadline,local:local(r,c)},record),None=>s}
}

pub proof fn first_query(pre:Seq<prep::Cut>,record:Seq<u8>,r:ReadResult,c:Cutoff)
    requires record.len()==16,forall|i:int|0<=i<pre.len() ==> !(#[trigger] pre[i] is Ticket),
    ensures ({
        let a=prep::run(pre,record);let s=direct(pre,record,r,c);
        let present=local(r,c) && (a.registered matches Some((at,_)) && at<0);
        &&& a.bit.is_none() && a.frozen.is_none()
        &&& s.bit==if reached(c) {Some(present)} else {None}
        &&& s.frozen==if reached(c) && present {Some(record)} else {None}
    }),decreases pre.len(),
{
    if pre.len()>0 {
        first_query(pre.drop_last(),record,r,c);
        assert(!(pre.last() is Ticket));
    }
    prep::provenance(pre,record);
}

// Store position and stop are monotonic-time samples for this profile.
// A successfully validated packet can still lack a published store or a
// completed timer wait. WakePath retains PID, inode, packet and sample checks.
pub open spec fn message(p:clock::WakePath,b:Option<bool>,delay:nat,stop:nat)->Option<(bool,nat)> {
    let stored=clock::observer_events(p,true,b).0;
    match stored {Some((_,(_,sample)))=>clock::gated_view(stored,sample+delay,stop).0,None=>None}
}
pub proof fn published(p:clock::WakePath,b:Option<bool>,delay:nat,stop:nat)
    ensures message(p,b,delay,stop) matches Some((v,stamp)) ==> b==Some(v) &&
        (p.store matches Some(at) && at<=stop) && stamp>=p.target && stamp+delay<=stop,
{}

// Genuine accepts a credentialed one-byte packet without testing a private
// latch. Equality to the genuine checkpoint bit uses the enrolled FIFO unlink
// witness. Failed credentials and missing/truncated packets stay observable
// through WakePath instead of being substituted with a positive receipt.
pub struct Origin {pub owners:clock::Owners,pub prefix:Seq<clock::ChannelOp>,pub actor:nat}
pub open spec fn from_owner(k:Origin,p:clock::WakePath,b:bool)->bool {
    let raw=clock::check_process(Some(p.pid),Some(p.enrolled),p.key,p.packet);
    match raw {Some(Some((bytes,stamp)))=>{
        let w=clock::OwnedReceipt{owners:k.owners,ops:k.prefix,reader:k.actor,bit:b,target:p.target,stamp,seen:None};
        clock::owned_packet(w)==Some((bytes,stamp))
    },_=>true}
}
pub open spec fn genuine_message(p:clock::WakePath,delay:nat,stop:nat)->Option<(bool,nat)> {
    let stored=clock::observer_events(p,false,None).0;
    match stored {Some((_,(_,stamp)))=>clock::gated_view(stored,stamp+delay,stop).0,None=>None}
}
pub proof fn genuine_marker(k:Origin,p:clock::WakePath,b:bool,delay:nat,stop:nat)
    requires from_owner(k,p,b),
    ensures genuine_message(p,delay,stop) matches Some((v,stamp)) ==> v==b &&
        stamp>=p.target && stamp+delay<=stop && (p.store matches Some(at) && at<=stop),
{
    let raw=clock::check_process(Some(p.pid),Some(p.enrolled),p.key,p.packet);
    if let Some(Some((bytes,stamp)))=raw {
        let w=clock::OwnedReceipt{owners:k.owners,ops:k.prefix,reader:k.actor,bit:b,target:p.target,stamp,seen:None};
        clock::exclusive_receive(k.owners,b,k.prefix,k.actor);
        assert(bytes==seq![crate::atomic_receiver_game::wire(b)]);
        assert(bytes[0]==crate::atomic_receiver_game::wire(b));
    }
}

pub open spec fn faithful<H>(ticks:Seq<reads::Tick<H>>,p:clock::WakePath,b:Option<bool>,delay:nat,stop:nat)->bool {
    forall|i:int|0<=i<ticks.len() && (#[trigger] ticks[i]).op==reads::Op::Control(slot::Cut::GatePassed) ==>
        message(p,b,delay,stop) matches Some((true,_))
}
pub enum TimerReturn { Interrupted, Pending, Failed, Elapsed(nat) }
pub struct Timer {
    // Enrolled (thread id, thread-inode) and the traced timer caller.
    pub reader:(nat,nat),pub caller:(nat,nat),pub attempts:Seq<(nat,TimerReturn)>,
}
pub open spec fn completed(timer:Timer,target:nat,stop:nat)->bool {
    timer.reader==timer.caller && timer.reader.0>0 && timer.reader.1>0 &&
        exists|k:int| 0<=k<timer.attempts.len() && (#[trigger] timer.attempts[k]).0==target
        && (timer.attempts[k].1 matches TimerReturn::Elapsed(at) && target<=at<=stop)
        && forall|j:int|0<=j<k ==> #[trigger] timer.attempts[j]==(target,TimerReturn::Interrupted)
}
// The enrolled publisher installs its qualified receipt before waiting.
// Monotonic clock readings are retained for the successful absolute wait
// and the store. An unobserved store, pending timer or EINTR alone is insufficient.
pub open spec fn traced<H>(ticks:Seq<reads::Tick<H>>,p:clock::WakePath,b:Option<bool>,delay:nat,
    stop:nat,timer:Timer)->bool {
    forall|i:int|0<=i<ticks.len() && (#[trigger] ticks[i]).op==reads::Op::Control(slot::Cut::GatePassed)
        ==> (clock::observer_events(p,true,b).0 matches Some((store,(true,t)))
            && store<=stop && completed(timer,t+delay,stop))
}
pub proof fn traced_gate<H>(ticks:Seq<reads::Tick<H>>,p:clock::WakePath,b:Option<bool>,delay:nat,
    stop:nat,timer:Timer)
    requires traced(ticks,p,b,delay,stop,timer),
    ensures faithful(ticks,p,b,delay,stop),
{
    assert forall|i:int|0<=i<ticks.len() && (#[trigger] ticks[i]).op==reads::Op::Control(slot::Cut::GatePassed)
        implies (message(p,b,delay,stop) matches Some((true,_))) by {
        let stored=clock::observer_events(p,true,b).0.unwrap();
        let target=stored.1.1+delay;
        assert(completed(timer,target,stop));
        let k=choose|k:int|0<=k<timer.attempts.len() && (#[trigger] timer.attempts[k]).0==target
            && (timer.attempts[k].1 matches TimerReturn::Elapsed(at) && target<=at<=stop)
            && forall|j:int|0<=j<k ==> #[trigger] timer.attempts[j]==(target,TimerReturn::Interrupted);
        assert(target<=stop);
    }
}
pub proof fn stopped_cover<H>(pre:Seq<prep::Cut>,record:Seq<u8>,r:ReadResult,c:Cutoff,
    p:clock::WakePath,delay:nat,stop:nat,ticks:Seq<reads::Tick<H>>)
    requires record.len()==16,forall|i:int|0<=i<pre.len() ==> !(#[trigger] pre[i] is Ticket),
        faithful(ticks,p,direct(pre,record,r,c).bit,delay,stop),
    ensures ({
        let s=direct(pre,record,r,c);let msg=message(p,s.bit,delay,stop);
        let x=reads::run(ticks,s.frozen);
        &&& x.seen==reads::collected(x.history)
        &&& reads::public_rows(x.history)==reads::public_events(ticks)
        &&& x.seen.len()>0 ==> x.seen.is_prefix_of(reads::body(Some(record))) &&
            slot::run(x.cuts,s.frozen).input==Some(record) && s.bit==Some(true) && local(r,c)
        &&& (exists|i:int|0<=i<x.history.len() && reads::positive_reply(#[trigger] x.history[i].1)) ==>
            reached(c) && local(r,c) && (prep::run(pre,record).registered matches Some((at,_)) && at<0)
            && (msg matches Some((true,stamp)) && stamp>=p.target && stamp+delay<=stop)
    }),
{
    first_query(pre,record,r,c);
    let s=direct(pre,record,r,c);let x=reads::run(ticks,s.frozen);
    reads::stopped_reads(ticks,s.frozen);
    if x.seen.len()>0 {
        assert(x.seen.is_prefix_of(reads::body(Some(record))));
    }
    published(p,s.bit,delay,stop);
    if !(message(p,s.bit,delay,stop) matches Some((true,_))) {
        assert forall|i:int|0<=i<ticks.len() && (#[trigger] ticks[i]).op==reads::Op::Control(slot::Cut::GatePassed)
            implies gate::visible(None,delay,stop) by {}
        gate::cover_clock_stop(ticks,s.frozen,None,delay,stop);
    }
}

// All positions are in the enrolled epoch's event order; ns uses its one
// monotonic clock. Equal readings can describe distinct, ordered events.
pub struct Moment {pub order:nat,pub ns:nat}
pub open spec fn no_later(x:Moment,y:Moment)->bool {
    x.order<=y.order && x.ns<=y.ns && (x.order==y.order ==> x.ns==y.ns)
}
pub struct PublisherTimes {
    pub sampled:Moment,pub installed:Moment,pub issued:Moment,pub returned:Moment,
    pub attempt:nat,
}
pub open spec fn at_gate(p:clock::WakePath,bit:Option<bool>,delay:nat,timer:Timer,
    w:PublisherTimes,gate_tick:Moment)->bool {
    let target=w.sampled.ns+delay;let k=w.attempt as int;
    &&& clock::observer_events(p,true,bit).0==Some((w.installed.ns,(true,w.sampled.ns)))
    &&& w.sampled.order<w.installed.order<w.issued.order<w.returned.order
    &&& w.sampled.ns<=w.installed.ns<=w.issued.ns<=w.returned.ns
    &&& no_later(w.returned,gate_tick)
    &&& timer.reader==timer.caller && timer.reader.0>0 && timer.reader.1>0
    &&& w.attempt<timer.attempts.len()
    &&& timer.attempts[k]==(target,TimerReturn::Elapsed(w.returned.ns)) && target<=w.returned.ns
    &&& forall|j:int|0<=j<k ==> #[trigger] timer.attempts[j]==(target,TimerReturn::Interrupted)
}
// Times and positions must be supported by the native trace or by bounds
// establishing these comparisons. No timing witness is demanded on a trace
// lacking a gate. Every accepted gate is checked at its own event position.
pub open spec fn ordered<H>(ticks:Seq<reads::Tick<H>>,times:Seq<Moment>,p:clock::WakePath,
    bit:Option<bool>,delay:nat,timer:Timer,w:PublisherTimes)->bool {
    &&& ticks.len()==times.len()
    &&& forall|i:int,j:int|0<=i<=j<times.len() ==> no_later(#[trigger] times[i],#[trigger] times[j])
    &&& forall|i:int|0<=i<ticks.len() && (#[trigger] ticks[i]).op==reads::Op::Control(slot::Cut::GatePassed)
        ==> at_gate(p,bit,delay,timer,w,times[i])
}
pub proof fn prefix_gate<H>(ticks:Seq<reads::Tick<H>>,times:Seq<Moment>,p:clock::WakePath,
    bit:Option<bool>,delay:nat,timer:Timer,w:PublisherTimes,k:nat,end:Moment)
    requires ordered(ticks,times,p,bit,delay,timer,w),k<=ticks.len(),
        k>0 ==> no_later(times[k as int-1],end),
    ensures traced(ticks.take(k as int),p,bit,delay,end.ns,timer),
        faithful(ticks.take(k as int),p,bit,delay,end.ns),
        forall|i:int|0<=i<k && (#[trigger] ticks[i]).op==reads::Op::Control(slot::Cut::GatePassed) ==>
            no_later(w.returned,times[i]) && w.installed.ns<=w.returned.ns<=times[i].ns<=end.ns,
{
    let prefix=ticks.take(k as int);
    assert forall|i:int|0<=i<prefix.len() && (#[trigger] prefix[i]).op==reads::Op::Control(slot::Cut::GatePassed)
        implies (clock::observer_events(p,true,bit).0 matches Some((store,(true,t)))
            && store<=end.ns && completed(timer,t+delay,end.ns)) by {
        assert(prefix[i]==ticks[i]);
        assert(no_later(times[i],times[k as int-1]));
        assert(at_gate(p,bit,delay,timer,w,times[i]));
        let target=w.sampled.ns+delay;let j=w.attempt as int;
        assert(timer.attempts[j].1 matches TimerReturn::Elapsed(at) && target<=at<=end.ns);
        assert(exists|k:int| 0<=k<timer.attempts.len() && (#[trigger] timer.attempts[k]).0==target
            && (timer.attempts[k].1 matches TimerReturn::Elapsed(at) && target<=at<=end.ns)
            && forall|j:int|0<=j<k ==> #[trigger] timer.attempts[j]==(target,TimerReturn::Interrupted));
    }
    assert forall|i:int|0<=i<k && (#[trigger] ticks[i]).op==reads::Op::Control(slot::Cut::GatePassed)
        implies no_later(w.returned,times[i]) && w.installed.ns<=w.returned.ns<=times[i].ns<=end.ns by {
        assert(no_later(times[i],times[k as int-1]));
    }
    traced_gate(prefix,p,bit,delay,end.ns,timer);
}

// Apply the stronger certificate to the actual exchange/worker return pair
// at an arbitrary prefix. No independent record or readiness bit is supplied.
pub proof fn prefix_reader<H>(out:(ex::Result,([u8;16],bool)),pre:Seq<prep::Cut>,c:Cutoff,
    ticks:Seq<reads::Tick<H>>,times:Seq<Moment>,p:clock::WakePath,delay:nat,timer:Timer,
    w:PublisherTimes,k:nat,end:Moment)
    requires forall|i:int|0<=i<pre.len() ==> !(#[trigger] pre[i] is Ticket),
        ordered(ticks,times,p,direct(pre,out.1.0@,out.0.client,c).bit,delay,timer,w),
        k<=ticks.len(),k>0 ==> no_later(times[k as int-1],end),
    ensures ({
        let s=direct(pre,out.1.0@,out.0.client,c);
        let prefix=ticks.take(k as int);let v=reads::run(prefix,s.frozen);
        &&& reads::public_rows(v.history)==reads::public_events(prefix)
        &&& v.seen.len()>0 ==> v.seen.is_prefix_of(reads::body(Some(out.1.0@))) &&
            slot::run(v.cuts,s.frozen).input==Some(out.1.0@)
        &&& (exists|i:int|0<=i<v.history.len() && reads::positive_reply(#[trigger] v.history[i].1)) ==>
            reached(c) && local(out.0.client,c) && (message(p,s.bit,delay,end.ns) matches Some((true,stamp))
                && stamp>=p.target && stamp+delay<=end.ns)
    })
{
    let s=direct(pre,out.1.0@,out.0.client,c);
    prefix_gate(ticks,times,p,s.bit,delay,timer,w,k,end);
    stopped_cover(pre,out.1.0@,out.0.client,c,p,delay,end.ns,ticks.take(k as int));
}

// Moving a gate earlier in the execution is observable even if the timer
// return has the same clock reading and the later observation horizon passes.
pub proof fn early_gate_rejected(p:clock::WakePath,bit:Option<bool>,delay:nat,timer:Timer,w:PublisherTimes,
    legitimate:Moment,early:Moment)
    requires at_gate(p,bit,delay,timer,w,legitimate),early.order<w.returned.order,
        early.ns==w.returned.ns,
    ensures !at_gate(p,bit,delay,timer,w,early),
{}

// Two independently computed protected results. This proof wrapper composes
// the source operations. It specifies no scheduling order between the two
// native workers or between a local receipt and remote server confirmation.
// Apply its two role projections to their own exchanges in a paired game.
pub fn exchange_handoff<P:Primitives,S:Io,C:Io,D:Hash,F:FnMut()->bool,G:FnMut()->bool,H>(
    server:&mut Channel<P>,peer:&mut S,client:&mut C,awaiting:PaddedAwaiting<P>,
    rx:&mut[u8],scratch:&mut[u8],dest:&mut[u8],decoder:&mut Decoder,logits:&mut[f32],cancelled:&mut F,
    tx:&mut[u8;30],sealed:&mut[u8;50],received:&mut[u8;50],opening:&mut[u8],output:&mut[u8],
    private:&mut Decoder,private_logits:&mut[f32],private_text:&str,private_cancel:G,
    Ghost(private_request):Ghost<Seq<u8>>,Ghost(session):Ghost<(Session,Seq<Seq<u8>>)>,
    Ghost(id):Ghost<Seq<u8>>,Ghost(user):Ghost<Seq<u8>>,Ghost(key):Ghost<Seq<u8>>,Ghost(sent):Ghost<Seq<u8>>,
    Ghost(c):Ghost<Cutoff>,Ghost(pre):Ghost<Seq<prep::Cut>>,Ghost(p):Ghost<clock::WakePath>,
    Ghost(delay):Ghost<nat>,Ghost(stop):Ghost<nat>,Ghost(ticks):Ghost<Seq<reads::Tick<H>>>,
    Ghost(genuine_path):Ghost<clock::WakePath>,Ghost(origin):Ghost<Origin>,Ghost(timer):Ghost<Timer>)
    ->(out:(ex::Result,([u8;16],bool)))
    requires awaiting.valid(),native_float::native_model(),old(decoder).valid(),old(private).valid(),
        old(decoder).limit()>=v3_prompt::PREFILL_SLOTS+2,old(logits).len()==qwen3::VOCAB,
        old(private).limit()>=v3_prompt::PREFILL_SLOTS+2,old(private_logits).len()==qwen3::VOCAB,
        forall|f:F| f.requires(()),forall|f:G|f.requires(()),
        qwen::request_for(private_text.spec_bytes(),private_request),
        forall|i:int|0<=i<pre.len() ==> !(#[trigger] pre[i] is Ticket),
    ensures ({
        let r=out.0;let record=out.1.0@;
        let wire_body=qwen::evaluator(old(decoder).model_weights())(user,r.evaluated.unwrap().1);
        let cutoff=genuine(r.client,final(output)@,c);
        let cover=direct(pre,record,r.client,c);let view=reads::run(ticks,cover.frozen);
        let observed=message(p,cover.bit,delay,stop);
        let frame=effects::frame(final(sealed)@.skip(4));
        &&& record==qwen::evaluator(old(private).model_weights())(private_text.spec_bytes(),out.1.1)
        &&& !local(r.client,c) || !reached(c) ==> cutoff.is_none() && cover.frozen.is_none()
        &&& reached(c) && from_owner(origin,genuine_path,cutoff.is_some()) ==>
            (genuine_message(genuine_path,delay,stop) matches Some((b,t)) ==> b==cutoff.is_some()
                && t>=genuine_path.target && t+delay<=stop)
        &&& cutoff.is_some() ==> cutoff==reader::candidate(r.client,final(output)@) && local(r.client,c)
        &&& final(client).received().len()<old(client).received().len()+50 ==> cutoff.is_none()
        &&& ex::attributed(*old(server),awaiting,session,id,user,key,sent,
             (old(rx)@.len(),old(scratch)@.len(),old(dest)@.len()),old(peer).received(),r.inbound@)
            && final(client).received()==old(client).received()+frame &&
              (paired_operand(*old(server),awaiting,wire_body) ||
                P::open_model(awaiting.transport().receive_key(),0,Seq::empty(),frame.skip(4))==
                Some(response::plain(awaiting.request_record(),wire_body))) ==> ({
                &&& cutoff==if reached(c) && local(r.client,c) {Some(wire_body)} else {None}
                &&& cutoff.is_some() && cover.frozen.is_some() && old(private).model_weights()==old(decoder).model_weights()
                    && user==private_text.spec_bytes() && r.evaluated.unwrap().1==out.1.1 ==>
                    cover.frozen==cutoff && view.seen.is_prefix_of(reads::body(cutoff))
            })
        &&& cover.frozen.is_some() ==> cover.frozen==Some(record) && reached(c) && local(r.client,c)
        &&& traced(ticks,p,cover.bit,delay,stop,timer) ==> ({
            &&& reads::public_rows(view.history)==reads::public_events(ticks)
            &&& view.seen.len()>0 ==> view.seen.is_prefix_of(reads::body(Some(record))) &&
                slot::run(view.cuts,cover.frozen).input==Some(record)
            &&& (exists|i:int|0<=i<view.history.len() && reads::positive_reply(#[trigger] view.history[i].1)) ==>
                reached(c) && local(r.client,c) && (observed matches Some((true,t)) && p.target<=t && t+delay<=stop)
        })
    }),
{
    let r=ex::exchange::<P,S,C,D,F>(server,peer,client,awaiting,rx,scratch,dest,decoder,logits,cancelled,
        tx,sealed,received,opening,output,Ghost(session),Ghost(id),Ghost(user),Ghost(key),Ghost(sent));
    let answer=prep::prepare_for_request(private,private_text,private_logits,private_cancel,Ghost(private_request),
        Ghost(private_text.spec_bytes()),Ghost(pre)).unwrap();
    proof {
        let wire_body=qwen::evaluator(old(decoder).model_weights())(user,r.evaluated.unwrap().1);
        let frame=effects::frame(sealed@.skip(4));
        if ex::attributed(*old(server),awaiting,session,id,user,key,sent,
            (old(rx)@.len(),old(scratch)@.len(),old(dest)@.len()),old(peer).received(),r.inbound@)
            && paired_operand(*old(server),awaiting,wire_body) {
            crate::peer_response_keys::reply_opens(*old(server),awaiting,awaiting.request_record(),wire_body,frame);
        }
        let present=genuine(r.client,output@,c).is_some();
        if from_owner(origin,genuine_path,present) {genuine_marker(origin,genuine_path,present,delay,stop);}
        first_query(pre,answer.0@,r.client,c);
        let frozen=direct(pre,answer.0@,r.client,c).frozen;
        reads::stopped_reads(ticks,frozen);
        let seen=reads::run(ticks,frozen).seen;
        assert(seen.is_prefix_of(reads::body(frozen)));
        if traced(ticks,p,direct(pre,answer.0@,r.client,c).bit,delay,stop,timer) {
            traced_gate(ticks,p,direct(pre,answer.0@,r.client,c).bit,delay,stop,timer);
            stopped_cover(pre,answer.0@,r.client,c,p,delay,stop,ticks);
        }
    }
    (r,answer)
}

} // verus!
