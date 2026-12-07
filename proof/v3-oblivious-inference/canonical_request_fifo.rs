//! Request-direction FIFO evidence at the server's request-read cut.
//! A flow identifier includes connection identity, direction, and incarnation.
//! The certificate records endpoint observations, including partial returns.
use crate::canonical_slot_exchange as client;
use date_boundary::{client::Established, noise_nk::{Channel,Primitives}, stream::{Raw,Step}};
use vstd::prelude::*;

verus! {
pub enum Event<E> {
    // One accepted slice from this request write's advancing operand.
    Request(E,nat),
    // Any competing write on this flow, or unrelated traffic on another.
    OtherWrite(E,Seq<u8>),
    // The actual raw read return, caller buffer, and endpoint log after the call.
    Read(E,Step,Seq<u8>,Seq<u8>),
}

pub struct State {
    pub offered:nat, pub queue:Seq<u8>, pub read:Seq<u8>, pub received:Seq<u8>, pub aligned:bool,
}

pub open spec fn initial(before:Seq<u8>,pending:Seq<u8>)->State {
    State{offered:0,queue:pending,read:Seq::empty(),received:before,aligned:pending.len()==0}
}

pub open spec fn delta(step:Step,buffer:Seq<u8>)->Seq<u8> {
    match step {Step::Progress(n)=>buffer.take(n as int), _=>Seq::empty()}
}

// This is the existing one-call contract of the native stream adaptor. Matching
// the corresponding read to the selected FIFO is a separate transport premise.
pub fn observe_once<S:Raw>(stream:&mut S,buffer:&mut[u8])->(step:Step)
    ensures final(stream).received()==old(stream).received()+delta(step,final(buffer)@),
        step matches Step::Progress(n) ==> n<=final(buffer).len(),
{
    let step=stream.read_once(buffer);
    assert(old(stream).received()+Seq::<u8>::empty() =~= old(stream).received());
    step
}

// Checked::write_all offers the remaining suffix on each raw write. A positive
// return supplies exactly the Request slice for this event; no peer read follows
// from that return. A stopped call with an unknown accepted count needs separate
// kernel evidence before such an event can be entered.
pub fn offer_once<S:Raw>(stream:&mut S,operand:&[u8],offset:usize)->(step:Step)
    requires offset<=operand.len()
    ensures step matches Step::Progress(n) ==> offset+n<=operand.len() &&
        final(stream).observed()==old(stream).observed()+operand@.subrange(offset as int,offset+n),
        !(step is Progress) ==> final(stream).observed()==old(stream).observed(),
{
    let step=stream.write_once(&operand[offset..]);
    proof {
        if let Step::Progress(n)=step {
            assert(operand@.skip(offset as int).take(n as int) =~= operand@.subrange(offset as int,offset+n));
        }
    }
    step
}

pub open spec fn advance<E>(s:State,flow:E,wire:Seq<u8>,e:Event<E>)->Option<State> {
    match e {
        Event::Request(id,n)=>if id!=flow {Some(s)} else if s.offered+n<=wire.len() {
            Some(State{offered:s.offered+n,queue:s.queue+wire.subrange(s.offered as int,(s.offered+n) as int),..s})
        } else {None},
        Event::OtherWrite(id,b)=>if id!=flow {Some(s)} else {
            Some(State{queue:s.queue+b,aligned:s.aligned && (b.len()==0 || s.offered==wire.len()),..s})
        },
        Event::Read(id,step,buffer,after)=>if id!=flow {Some(s)} else {
            let bytes=delta(step,buffer);
            if (step matches Step::Progress(n) ==> n<=buffer.len()) &&
                bytes.is_prefix_of(s.queue) && after==s.received+bytes {
                Some(State{queue:s.queue.skip(bytes.len() as int),read:s.read+bytes,received:after,..s})
            } else {None}
        },
    }
}

pub open spec fn run<E>(before:Seq<u8>,pending:Seq<u8>,flow:E,wire:Seq<u8>,events:Seq<Event<E>>)->Option<State>
    decreases events.len()
{
    if events.len()==0 { Some(initial(before,pending)) }
    else { match run(before,pending,flow,wire,events.drop_last()) {
        Some(s)=>advance(s,flow,wire,events.last()), None=>None }}
}

pub open spec fn sound_state(s:State,before:Seq<u8>,wire:Seq<u8>)->bool {
    let stream=s.read+s.queue;
    &&& s.received==before+s.read && s.offered<=wire.len()
    &&& s.aligned ==> wire.take(s.offered as int).is_prefix_of(stream) &&
        (s.offered<wire.len() ==> stream==wire.take(s.offered as int))
}

proof fn preserve<E>(s:State,t:State,before:Seq<u8>,flow:E,w:Seq<u8>,e:Event<E>)
    requires sound_state(s,before,w),advance(s,flow,w,e)==Some(t)
    ensures sound_state(t,before,w)
{
    let stream=s.read+s.queue;
    match e {
        Event::Request(id,n) if id==flow=>{
            let piece=w.subrange(s.offered as int,(s.offered+n) as int);
            assert(t.read+t.queue =~= stream+piece);
            assert(w.take((s.offered+n) as int) =~= w.take(s.offered as int)+piece);
            if n==0 {assert(t.read+t.queue =~= stream);}
        }
        Event::OtherWrite(id,b) if id==flow=>{
            assert(t.read+t.queue =~= stream+b);
            if s.aligned && t.aligned {
                assert((t.read+t.queue).take(s.offered as int) =~= w.take(s.offered as int));
            }
        }
        Event::Read(id,step,buffer,_) if id==flow=>{
            let b=delta(step,buffer);
            assert(b+s.queue.skip(b.len() as int) =~= s.queue);
            assert(t.read+t.queue =~= stream);
            assert(t.received =~= before+t.read);
        }
        _=>{}
    }
}

// Bytes from a previous request, a competing writer before this frame completes,
// or observations on a different flow supply no selected-frame attribution.
pub proof fn prefix<E>(before:Seq<u8>,pending:Seq<u8>,flow:E,wire:Seq<u8>,events:Seq<Event<E>>)
    requires run(before,pending,flow,wire,events).is_some()
    ensures ({
        let s=run(before,pending,flow,wire,events).unwrap();
        &&& sound_state(s,before,wire)
        &&& s.aligned && s.read.len()<=wire.len() ==> ({
            &&& s.read.len()<=s.offered
            &&& s.received==before+wire.take(s.read.len() as int)
            &&& (s.received==before+wire)==(s.read.len()==wire.len())
        })
    })
    decreases events.len()
{
    let s=run(before,pending,flow,wire,events).unwrap();
    if events.len()>0 {
        let prior=events.drop_last();
        prefix(before,pending,flow,wire,prior);
        preserve(run(before,pending,flow,wire,prior).unwrap(),s,before,flow,wire,events.last());
    } else {
        assert(before+Seq::<u8>::empty() =~= before);
        assert(wire.take(0) =~= Seq::<u8>::empty());
        assert(s==initial(before,pending));
        assert(s.read+s.queue =~= pending);
        assert(sound_state(s,before,wire));
    }
    assert(sound_state(s,before,wire));
    if s.aligned && s.read.len()<=wire.len() {
        let stream=s.read+s.queue;
        assert(s.read.len()<=s.offered);
        assert(stream.take(s.read.len() as int) =~= s.read);
        assert(s.read =~= wire.take(s.read.len() as int)) by {
            assert forall|i:int| 0<=i<s.read.len() implies s.read[i]==wire.take(s.read.len() as int)[i] by {
                assert(stream[i]==s.read[i]);
                assert(stream.take(s.offered as int)[i]==stream[i]);
            }
        }
        assert(wire.take(wire.len() as int) =~= wire);
        if s.received==before+wire {assert(s.received.len()==before.len()+wire.len());}
    }
}

// Read the actual fixed-width request, including ordinary refusal on a complete
// but unauthenticated frame. Only the selected endpoint snapshot is linked.
pub fn receive<P:Primitives,I:date_boundary::effects::Io,E>(peer:&mut Channel<P>,io:&mut I,
    cap:u32,rx:&mut[u8],scratch:&mut[u8],dest:&mut[u8],
    Ghost(token):Ghost<date_boundary::client::PaddedAwaiting<P>>,
    Ghost(channel):Ghost<(date_boundary::handshake::Session,Seq<Seq<u8>>)>,
    Ghost(id):Ghost<Seq<u8>>,Ghost(user):Ghost<Seq<u8>>,Ghost(key):Ghost<Seq<u8>>,Ghost(sent):Ghost<Seq<u8>>,
    Ghost(pending):Ghost<Seq<u8>>,Ghost(flow):Ghost<E>,Ghost(events):Ghost<Seq<Event<E>>>)
    -> (out:crate::direct_preparation::PeerRead)
    ensures date_boundary::fixed_read::consumed(old(io).received(),final(io).received(),final(rx)@,!(out is Incomplete)),
        out is Incomplete ==> *final(peer)==*old(peer) && final(dest)@==old(dest)@,
        out is Refused ==> date_boundary::operations::zero(final(dest)@),
        ({
            let before=old(io).received();
            let log=run(before,pending,flow,sent,events);
            let s=log.unwrap();
            log.is_some() && s.aligned && s.received==final(io).received() && final(rx).len()==sent.len() ==> ({
                &&& final(io).received()==before+sent.take(s.read.len() as int)
                &&& (out is Incomplete)==(s.read.len()<sent.len())
                &&& !(out is Incomplete) ==> final(rx)@==sent
                &&& s.read.len()==sent.len() && crate::direct_preparation::enrolled_frame(*old(peer),token,channel,
                    id,user,key,sent,cap,old(rx)@.len(),old(scratch)@.len(),old(dest)@.len()) &&
                    crate::direct_preparation::round_trip::<P>(key,sent,token.request_record(),cap) ==>
                    out==crate::direct_preparation::PeerRead::Opened(token.request_record().len() as usize)
            })
        })
{
    let ghost before=io.received();
    let out=crate::direct_preparation::read_sent_request(peer,io,cap,rx,scratch,dest,
        Ghost(token),Ghost(channel),Ghost(id),Ghost(user),Ghost(key),Ghost(sent));
    proof {
        if let Some(s)=run(before,pending,flow,sent,events) {
            prefix(before,pending,flow,sent,events);
            if s.aligned && s.received==io.received() && rx.len()==sent.len() {
                assert(io.received().len()==before.len()+s.read.len());
                if !(out is Incomplete) {
                    assert(rx@.take(rx@.len() as int) =~= rx@);
                    assert((before+rx@).skip(before.len() as int) =~= rx@);
                    assert((before+sent).skip(before.len() as int) =~= sent);
                }
            }
        }
    }
    out
}

// Bind r.inbound to the selected server endpoint's observed snapshot at the
// actual request-read boundary, before any receipt read on that connection.
// Evaluating request_join on a reflexive transcript retains precisely its
// session, capacity, buffer and per-ciphertext requirements.
pub proof fn exchange_cut<P:Primitives,E>(completed:client::Completed,session:Established<Channel<P>>,
    server:Channel<P>,wire:Seq<u8>,sizes:(nat,nat,nat),before:Seq<u8>,pending:Seq<u8>,flow:E,
    events:Seq<Event<E>>)
    requires run(before,pending,flow,wire,events).is_some(), ({
        let s=run(before,pending,flow,wire,events).unwrap();
        s.aligned && s.read.len()<=wire.len() && completed.exchange.inbound@==s.received
    }),
    ensures ({
        let s=run(before,pending,flow,wire,events).unwrap();
        let req=completed.request@;
        &&& completed.exchange.inbound@==before+wire.take(s.read.len() as int)
        &&& (completed.exchange.inbound@==before+wire)==(s.read.len()==wire.len())
        &&& client::request_join(session,server,wire,req,sizes,before,completed.exchange.inbound@)
            ==(s.read.len()==wire.len() && client::request_join(session,server,wire,req,sizes,before,before+wire))
    })
{
    prefix(before,pending,flow,wire,events);
}
// The selected TCP -> VSOCK direction in the parent uses io::copy. At these
// two endpoint cuts the VSOCK request operand is the prefix actually read at
// TCP. A one-hop send completion alone supplies neither of the read counts.
pub proof fn relay_cut<P:Primitives,T,V>(completed:client::Completed,session:Established<Channel<P>>,
    server:Channel<P>,wire:Seq<u8>,sizes:(nat,nat,nat),tcp_before:Seq<u8>,tcp_pending:Seq<u8>,
    tcp:T,tcp_events:Seq<Event<T>>,before:Seq<u8>,pending:Seq<u8>,vsock:V,vsock_events:Seq<Event<V>>)
    requires ({
        let left=run(tcp_before,tcp_pending,tcp,wire,tcp_events);
        let right=run(before,pending,vsock,left.unwrap().read,vsock_events);
        &&& left.is_some() && left.unwrap().aligned && left.unwrap().read.len()<=wire.len()
        &&& right.is_some() && right.unwrap().aligned && right.unwrap().read.len()<=left.unwrap().read.len()
        &&& completed.exchange.inbound@==right.unwrap().received
    })
    ensures ({
        let l=run(tcp_before,tcp_pending,tcp,wire,tcp_events).unwrap();
        let r=run(before,pending,vsock,l.read,vsock_events).unwrap();
        let req=completed.request@;
        &&& r.read.len()<=r.offered<=l.read.len()<=l.offered<=wire.len()
        &&& completed.exchange.inbound@==before+wire.take(r.read.len() as int)
        &&& (completed.exchange.inbound@==before+wire)==(r.read.len()==wire.len())
        &&& client::request_join(session,server,wire,req,sizes,before,completed.exchange.inbound@)
            ==(r.read.len()==wire.len() && client::request_join(session,server,wire,req,sizes,before,before+wire))
    })
{
    prefix(tcp_before,tcp_pending,tcp,wire,tcp_events);
    let l=run(tcp_before,tcp_pending,tcp,wire,tcp_events).unwrap();
    prefix(before,pending,vsock,l.read,vsock_events);
    let r=run(before,pending,vsock,l.read,vsock_events).unwrap();
    assert(l.read =~= wire.take(l.read.len() as int));
    assert(r.read =~= l.read.take(r.read.len() as int));
    assert(r.read =~= wire.take(r.read.len() as int));
    assert(wire.take(wire.len() as int) =~= wire);
    if completed.exchange.inbound@==before+wire {assert(r.received.len()==before.len()+wire.len());}
}

}
