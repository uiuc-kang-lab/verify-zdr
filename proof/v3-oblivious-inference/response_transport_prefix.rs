//! Return-path receipt forwarding across the selected TCP and VSOCK streams.
use crate::{receipt_peer_cut as leg,response_exchange as ex};
use confined_inference::{decoder::Decoder,native_float,qwen3,v3_prompt};
use date_boundary::{client::{PaddedAwaiting,ReadResult},effects::{self,Io,Hash},handshake::Session,
    noise_nk::{Channel,Primitives}};
use vstd::prelude::*;

verus! {

// Start after the earlier frames in this one connection/direction. TCP is the
// forwarding observer's send and the parent's receive; VSOCK is the parent's
// send and the enclave's receive. Returned and kernel-accepted counts may
// differ on either socket. Copy carries the bytes actually accepted by VSOCK.
pub struct State {pub tcp:leg::Cursor,pub vsock:leg::Cursor,pub forwarded:Seq<u8>}
pub enum Event { Tcp(leg::Event), Vsock(leg::Event), Copy(Seq<u8>) }
pub open spec fn step(s:State,e:Event,operand:Seq<u8>)->Option<State> {
    match e {
        Event::Tcp(a)=>match leg::step(s.tcp,a) {
            Some(t) if t.accepted<=operand.len()=>Some(State{tcp:t,..s}),_=>None,
        },
        Event::Vsock(leg::Event::Accept(_))=>None,
        Event::Vsock(a)=>match leg::step(s.vsock,a) {
            Some(v)=>Some(State{vsock:v,..s}),None=>None,
        },
        Event::Copy(bytes)=>{
            let first=s.vsock.accepted;let end=first+bytes.len();
            if end<=s.tcp.seen && bytes==operand.subrange(first as int,end as int) {
                match leg::step(s.vsock,leg::Event::Accept(bytes.len())) {
                    Some(v)=>Some(State{vsock:v,forwarded:s.forwarded+bytes,..s}),None=>None,
                }
            } else {None}
        },
    }
}
pub open spec fn run(h:Seq<Event>,operand:Seq<u8>)->Option<State> decreases h.len() {
    if h.len()==0 {Some(State{tcp:leg::initial(),vsock:leg::initial(),forwarded:seq![]})}
    else {match run(h.drop_last(),operand) {Some(s)=>step(s,h.last(),operand),None=>None}}
}
pub open spec fn valid(s:State,operand:Seq<u8>)->bool {
    &&& leg::valid(s.tcp) && leg::valid(s.vsock)
    &&& s.vsock.accepted<=s.tcp.seen && s.tcp.accepted<=operand.len()
    &&& s.forwarded==operand.take(s.vsock.accepted as int) && s.forwarded.len()==s.vsock.accepted
}
proof fn cursor_step(s:leg::Cursor,e:leg::Event,t:leg::Cursor)
    requires leg::valid(s),leg::step(s,e)==Some(t),
    ensures leg::valid(t),s.seen<=t.seen,s.accepted<=t.accepted,s.returned<=t.returned,
        s.closed ==> t.closed && t.accepted==s.accepted,
{
    let h=seq![e];assert(h.drop_first() =~= Seq::<leg::Event>::empty());
    leg::sound(s,h);
}
pub proof fn preserved(s:State,e:Event,operand:Seq<u8>,t:State)
    requires valid(s,operand),step(s,e,operand)==Some(t),
    ensures valid(t,operand),s.vsock.seen<=t.vsock.seen,s.vsock.accepted<=t.vsock.accepted,
        s.tcp.accepted<=t.tcp.accepted,s.tcp.seen<=t.tcp.seen,
        s.vsock.closed ==> t.vsock.closed && s.vsock.accepted==t.vsock.accepted,
{
    match e {
        Event::Tcp(a)=>cursor_step(s.tcp,a,t.tcp),
        Event::Vsock(a)=>cursor_step(s.vsock,a,t.vsock),
        Event::Copy(bytes)=>{
            cursor_step(s.vsock,leg::Event::Accept(bytes.len()),t.vsock);
            assert(s.forwarded+bytes =~= operand.take(t.vsock.accepted as int));
        },
    }
}
pub proof fn cuts(h:Seq<Event>,o:Seq<u8>,k:nat)
    requires k<=h.len(),run(h,o).is_some(),
    ensures ({
        let old=run(h.take(k as int),o);let end=run(h,o).unwrap();
        &&& valid(end,o) && old.is_some() && valid(old.unwrap(),o)
        &&& old.unwrap().vsock.seen<=end.vsock.seen && old.unwrap().vsock.accepted<=end.vsock.accepted
        &&& old.unwrap().tcp.seen<=end.tcp.seen && old.unwrap().tcp.accepted<=end.tcp.accepted
        &&& old.unwrap().vsock.closed ==> end.vsock.closed && old.unwrap().vsock.accepted==end.vsock.accepted
    }),decreases h.len(),
{
    if h.len()>0 {
        let p=h.drop_last();
        if k<h.len() {
            cuts(p,o,k);assert(p.take(k as int) =~= h.take(k as int));
        } else {cuts(p,o,p.len());}
        preserved(run(p,o).unwrap(),h.last(),o,run(h,o).unwrap());
    } else {assert(o.take(0) =~= Seq::<u8>::empty());}
    if k==h.len() {assert(h.take(k as int) =~= h);}
}

// A final server read can be joined to a later observer snapshot; an earlier
// snapshot bounds that read only if its VSOCK write side has already closed.
// Other directions, earlier protocol bytes, and concurrent sessions must be
// attributed before supplying these indices. They share event order, not a clock.
pub open spec fn compatible(h:Seq<Event>,o:Seq<u8>,read:nat,parent:nat)->bool {
    read<=h.len() && parent<=h.len() && run(h,o).is_some() &&
        (read<=parent || run(h.take(parent as int),o).unwrap().vsock.closed)
}
pub open spec fn consumed(h:Seq<Event>,o:Seq<u8>,read:nat)->Seq<u8> {
    let s=run(h.take(read as int),o).unwrap();s.forwarded.take(s.vsock.seen as int)
}
pub proof fn bound(h:Seq<Event>,o:Seq<u8>,read:nat,parent:nat)
    requires compatible(h,o,read,parent),
    ensures ({
        let s=run(h.take(parent as int),o).unwrap();let b=consumed(h,o,read);
        &&& run(h.take(parent as int),o).is_some() && valid(s,o)
        &&& b.is_prefix_of(s.forwarded) && s.forwarded.is_prefix_of(o.take(s.tcp.seen as int))
        &&& b.len()<=s.vsock.accepted<=s.tcp.seen<=s.tcp.accepted<=36
    }),
{
    cuts(h,o,read);cuts(h,o,parent);
    let from=h.take(read as int);let host=h.take(parent as int);
    let x=run(from,o).unwrap();let y=run(host,o).unwrap();
    if read<=parent {assert(host.take(read as int) =~= from);cuts(host,o,read);}
    else {assert(from.take(parent as int) =~= host);cuts(from,o,parent);}
    let b=consumed(h,o,read);
    assert(b =~= o.take(x.vsock.seen as int));
    assert(b.is_prefix_of(y.forwarded));
    assert(y.forwarded.is_prefix_of(o.take(y.tcp.seen as int)));
}

proof fn append(h:Seq<Event>,o:Seq<u8>,e:Event,s:State)
    requires run(h,o)==Some(s),
    ensures run(h.push(e),o)==step(s,e,o),
{assert(h.push(e).drop_last() =~= h);}

// Construct both continuations from a full collector TCP write and the same
// short VSOCK observation. The open writer can supply the rest before its
// syscall return. A terminal short writer leaves only the already accepted
// bytes for the server to drain.
pub open spec fn shared(o:Seq<u8>,n:nat)->Seq<Event> {
    let copied=if n==0 {Event::Vsock(leg::Event::Wait)} else {Event::Copy(o.take(n as int))};
    let ret=if n==0 {leg::Event::Wait} else {leg::Event::Return};
    Seq::empty().push(Event::Tcp(leg::Event::Accept(36))).push(Event::Tcp(leg::Event::Return))
        .push(Event::Tcp(leg::Event::Read(36))).push(copied).push(Event::Vsock(ret))
}
pub proof fn short_fork(o:Seq<u8>,n:nat)
    requires o.len()==36,n<36,
    ensures ({
        let p=shared(o,n);
        let drain=if n==0 {leg::Event::Wait} else {leg::Event::Read(n)};
        let close=p.push(Event::Vsock(leg::Event::Close));let slow=close.push(Event::Vsock(drain));
        let fast=p.push(Event::Copy(o.skip(n as int))).push(Event::Vsock(leg::Event::Read(36)));
        &&& run(p,o).is_some() && run(p,o).unwrap().tcp.returned==36 && run(p,o).unwrap().vsock.accepted==n
        &&& compatible(slow,o,slow.len(),close.len()) && consumed(slow,o,slow.len())==o.take(n as int)
        &&& run(fast,o).is_some() && !compatible(fast,o,fast.len(),p.len())
            && consumed(fast,o,fast.len())==o && run(fast,o).unwrap().vsock.returned==n
    })
{
    let a=Seq::empty().push(Event::Tcp(leg::Event::Accept(36)));
    let b=a.push(Event::Tcp(leg::Event::Return));
    let c=b.push(Event::Tcp(leg::Event::Read(36)));
    let v=if n==0 {Event::Vsock(leg::Event::Wait)} else {Event::Copy(o.take(n as int))};
    let d=c.push(v);let p=shared(o,n);
    assert(a.drop_last() =~= Seq::<Event>::empty());assert(b.drop_last() =~= a);
    assert(c.drop_last() =~= b);assert(d.drop_last() =~= c);assert(p.drop_last() =~= d);
    assert(o.subrange(0,n as int) =~= o.take(n as int));
    assert(o.subrange(n as int,36) =~= o.skip(n as int));
    assert(Seq::<u8>::empty()+o.take(n as int) =~= o.take(n as int));
    assert(o.take(0) =~= Seq::<u8>::empty());
    let init=State{tcp:leg::initial(),vsock:leg::initial(),forwarded:seq![]};
    let empty=Seq::<Event>::empty();
    append(empty,o,Event::Tcp(leg::Event::Accept(36)),init);
    let sa=State{tcp:leg::Cursor{accepted:36,..init.tcp},..init};
    assert(run(a,o)==Some(sa));
    append(a,o,Event::Tcp(leg::Event::Return),sa);
    let sb=State{tcp:leg::Cursor{returned:36,..sa.tcp},..sa};
    append(b,o,Event::Tcp(leg::Event::Read(36)),sb);
    let sc=State{tcp:leg::Cursor{seen:36,..sb.tcp},..sb};
    append(c,o,v,sc);
    let sd=State{vsock:leg::Cursor{accepted:n,..sc.vsock},forwarded:o.take(n as int),..sc};
    assert(run(d,o)==Some(sd));
    let done=if n==0 {leg::Event::Wait} else {leg::Event::Return};
    append(d,o,Event::Vsock(done),sd);
    let sp=State{vsock:leg::Cursor{returned:n,..sd.vsock},..sd};
    assert(run(p,o)==Some(sp));
    let close=p.push(Event::Vsock(leg::Event::Close));
    let drain=if n==0 {leg::Event::Wait} else {leg::Event::Read(n)};
    let slow=close.push(Event::Vsock(drain));
    let copy=p.push(Event::Copy(o.skip(n as int)));let fast=copy.push(Event::Vsock(leg::Event::Read(36)));
    append(p,o,Event::Vsock(leg::Event::Close),sp);
    append(close,o,Event::Vsock(drain),State{vsock:leg::Cursor{closed:true,..sp.vsock},..sp});
    append(p,o,Event::Copy(o.skip(n as int)),sp);
    assert(o.take(n as int)+o.skip(n as int) =~= o);
    append(copy,o,Event::Vsock(leg::Event::Read(36)),State{vsock:leg::Cursor{accepted:36,..sp.vsock},
        forwarded:o,..sp});
    assert(slow.take(close.len() as int) =~= close);assert(fast.take(p.len() as int) =~= p);
    assert(slow.take(slow.len() as int) =~= slow);assert(fast.take(fast.len() as int) =~= fast);
    assert(o.take(n as int)+o.skip(n as int) =~= o);
    assert(o.take(n as int).take(n as int) =~= o.take(n as int));assert(o.take(36) =~= o);
}

// Bind to the source's receipt-read start after its independently failing
// response write. No digest assumption about the forwarding observer's input.
pub fn exchange_cut<P:Primitives,S:Io,C:Io,D:Hash,F:FnMut()->bool>(server:&mut Channel<P>,
    peer:&mut S,client:&mut C,awaiting:PaddedAwaiting<P>,rx:&mut[u8],scratch:&mut[u8],dest:&mut[u8],
    decoder:&mut Decoder,logits:&mut[f32],cancelled:&mut F,tx:&mut[u8;30],sealed:&mut[u8;50],
    received:&mut[u8;50],opening:&mut[u8],output:&mut[u8],
    Ghost(session):Ghost<(Session,Seq<Seq<u8>>)>,Ghost(id):Ghost<Seq<u8>>,Ghost(user):Ghost<Seq<u8>>,
    Ghost(key):Ghost<Seq<u8>>,Ghost(sent):Ghost<Seq<u8>>,Ghost(h):Ghost<Seq<Event>>,
    Ghost(operand):Ghost<Seq<u8>>,Ghost(read):Ghost<nat>,Ghost(parent):Ghost<nat>)->(r:ex::Result)
    requires awaiting.valid(),native_float::native_model(),old(decoder).valid(),
        old(decoder).limit()>=v3_prompt::PREFILL_SLOTS+2,old(logits).len()==qwen3::VOCAB,
        forall|f:F| f.requires(()),
    ensures ({
        let digest=effects::frame(D::digest(final(sealed)@.skip(4))@);
        let b=consumed(h,operand,read);let host=run(h.take(parent as int),operand).unwrap();
        &&& C::complete_by_count() ==> ((r.client is Delivered)==
            (final(client).observed().len()==old(client).observed().len()+36))
        &&& (r.service is NoFrame || r.service is WriteFailed) ==> final(peer).received()==r.inbound@
        &&& compatible(h,operand,read,parent) && final(peer).received()==r.inbound@+b ==> ({
            &&& (r.service is Confirmed || r.service is Unconfirmed) ==>
                ((r.service is Confirmed)==(b==digest))
            &&& S::complete_by_count() && (r.evaluated matches Some((true,_))) &&
                final(peer).observed().len()==old(peer).observed().len()+50 ==> ({
                &&& ((r.service is Confirmed)==(b==digest))
                &&& host.vsock.accepted<36 ==> r.service is Unconfirmed
            })
            &&& r.service is Confirmed ==> b==digest && host.vsock.accepted==36 &&
                host.tcp.seen==36 && host.tcp.accepted==36 && host.forwarded==digest
            &&& host.vsock.accepted<36 ==> !(r.service is Confirmed)
            &&& host.vsock.accepted<36 && (r.service is Confirmed || r.service is Unconfirmed) ==>
                r.service is Unconfirmed
        })
    }),
{
    let r=ex::exchange::<P,S,C,D,F>(server,peer,client,awaiting,rx,scratch,dest,decoder,logits,cancelled,
        tx,sealed,received,opening,output,Ghost(session),Ghost(id),Ghost(user),Ghost(key),Ghost(sent));
    proof {
        if compatible(h,operand,read,parent) {
            bound(h,operand,read,parent);
            let b=consumed(h,operand,read);let digest=effects::frame(D::digest(sealed@.skip(4))@);
            let host=run(h.take(parent as int),operand).unwrap();
            if peer.received()==r.inbound@+b && r.service is Confirmed {
                assert((r.inbound@+b).skip(r.inbound@.len() as int) =~= b);
                assert((r.inbound@+digest).skip(r.inbound@.len() as int) =~= digest);
                assert(b==digest && digest.len()==36);
                assert(host.forwarded.len()==b.len());
                assert(host.forwarded =~= digest);
            }
        }
    }
    r
}

} // verus!
