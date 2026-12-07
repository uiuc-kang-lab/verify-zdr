//! Match the authenticated VM2 client writer to the exact-fill ideal activation.
use vstd::prelude::*;
use confined_boundary::{effects::{self,Hash,Io},noise_nk::Primitives,offer};
use vm2_source::{addressed as local,registry::Exchange,socket_route::{Route,completion::{Confirmation,Stage,vm2_socket as source}}};
use crate::{addressed::{self,Address},application,order,public_frames,reader,delivery,duplex::Frame,eager,forward::PublicPort,ideal,
    joint,joint_view as j,network_ideal as net,routing,schedule as s,service};

verus! {
pub open spec fn deferred()->service::Input {|_:Frame,_:Frame,_:Seq<u8>|None}
pub open spec fn transferred(bytes:Seq<u8>)->service::Input {|_:Frame,_:Frame,_:Seq<u8>|Some(bytes)}
pub open spec fn digest_frame<D:Hash>(frame:Seq<u8>)->Seq<u8> {effects::frame(D::digest(frame.skip(4))@)}
pub open spec fn receiver<P:PublicPort,D:Hash>(idx:Seq<Address>,gen:net::Generator<P>,st:net::State<P>,
    addr:Address,p:j::Policy)->(net::State<P>,s::Public,Seq<joint::PrivateReply>) {
    eager::world::<P,D>(idx,gen)(st,seq![],s::Action::Receive(addr,p,deferred()),((),seq![]))
}
pub open spec fn can_receive<D:Hash>(idx:Seq<Address>,m:ideal::Memory,a:Address,p:j::Policy,frame:Seq<u8>)->bool {
    let i=a.socket as int;
    &&& i<idx.len() && idx[i]==a && i<m.seen.len() && eager::ready(m,a.socket as nat)
    &&& !m.writers.contains_key(addressed::key(a))
    &&& m.seen[i].0.is_some() && j::project(m.seen[i].0,s::through(p).request)==m.seen[i].0
    &&& m.seen[i].1==Some(frame)
    &&& service::observe::<D>(s::through(p),deferred(),m.seen[i].0,Some(frame)).1
}
pub proof fn writer_row<P:PublicPort,D:Hash>(idx:Seq<Address>,gen:net::Generator<P>,st:net::State<P>,
    a:Address,p:j::Policy,frame:Seq<u8>)
    requires can_receive::<D>(idx,st.1.0,a,p,frame),frame.len()==61474,
        st.0.0.0.awaiting_receipt.contains_key(addressed::key(a)),
    ensures ({
        let k=addressed::key(a);let i=a.socket as int;let q=st.1.0.seen[i].0;
        let (next,event,delivered)=receiver::<P,D>(idx,gen,st,a,p);
        let o=service::observe::<D>(s::through(p),deferred(),q,Some(frame)).0;
        &&& event==s::Public::Delivery(delivery::Public::Receive(a,o))
        &&& o.response==Some(frame) && o.written==digest_frame::<D>(frame) && o.received==seq![] && !o.confirmed
        &&& delivered==seq![addressed::reply(a,st.0.0.0.awaiting_receipt[k].record)]
        &&& next.0.0.0.awaiting_receipt==st.0.0.0.awaiting_receipt.remove(k)
        &&& next.1.0.cursors==st.1.0.cursors && next.1.0.seen==st.1.0.seen
        &&& next.1.0.pending.contains_key(k) && next.1.0.pending[k]==(s::through(p),q,Some(frame))
        &&& receiver::<P,D>(idx,gen,next,a,p)==(next,s::Public::Delivery(delivery::Public::Refused(a)),seq![])
    }),
{}

// Keep the scheduler address attached to the exact linear source capability,
// including when a different worker published identical response bytes.
pub struct BoundConfirmation<I:Io,J:Io> {inner:Confirmation<I,J>,owner:Ghost<Address>}
impl<I:Io,J:Io> BoundConfirmation<I,J> {
    pub closed spec fn cap(&self)->Confirmation<I,J>{self.inner}
    pub closed spec fn address(&self)->Address{self.owner@}
}
pub fn release<I:Io,J:Io,N:Primitives,P:PublicPort,D:Hash>(r:Route<I,J>,x:&mut Exchange<N>,
    frame:[u8;61474],writer:&mut Ghost<bool>,Ghost(a):Ghost<Address>,Ghost(idx):Ghost<Seq<Address>>,
    Ghost(bindings):Ghost<Seq<local::Address>>,Ghost(gen):Ghost<net::Generator<P>>,
    Ghost(st):Ghost<net::State<P>>,Ghost(p):Ghost<j::Policy>)
    ->(parts:(Stage,Option<Vec<u8>>,BoundConfirmation<I,J>))
    requires old(x).valid(),old(x).pending(r.owner()),frame@.is_suffix_of(r.sockets().1.observed()),
        a.socket<bindings.len(),bindings[a.socket as int]==r.owner(),r.owner().attempt==a.attempt,r.owner().context==a.context,
        st.0.0.0.awaiting_receipt.contains_key(addressed::key(a)),
        st.0.0.0.awaiting_receipt[addressed::key(a)].record==
            old(x).state().0.awaiting_receipt[local::key(r.owner())].record,
        can_receive::<D>(idx,st.1.0,a,p,frame@),
    ensures parts.2.address()==a,parts.2.cap().frame()==frame@ && parts.2.cap().sockets().1==r.sockets().1,
        final(writer)@ ==> ({
            let (next,event,delivered)=receiver::<P,D>(idx,gen,st,a,p);
            let k=addressed::key(a);
            let o=service::observe::<D>(s::through(p),deferred(),st.1.0.seen[a.socket as int].0,Some(frame@)).0;
            &&& parts.0==Stage::Released && parts.1.is_some() && parts.2.cap().eligible()
            &&& parts.2.cap().sockets().0.received()==r.sockets().0.received()+frame@
            &&& event==s::Public::Delivery(delivery::Public::Receive(a,o))
            &&& parts.2.cap().sockets().0.observed()==r.sockets().0.observed()+o.written && o.written==digest_frame::<D>(frame@)
            &&& delivered==seq![addressed::reply(a,parts.1.unwrap()@)]
            &&& !next.0.0.0.awaiting_receipt.contains_key(k)
            &&& !final(x).state().0.awaiting_receipt.contains_key(local::key(r.owner()))
            &&& next.1.0.cursors==st.1.0.cursors && next.1.0.pending[k]==(s::through(p),st.1.0.seen[a.socket as int].0,Some(frame@))
            &&& receiver::<P,D>(idx,gen,next,a,p)==(next,s::Public::Delivery(delivery::Public::Refused(a)),seq![])
        }),
{
    let run=source::receive::<I,J,N,D>(r,x,frame,std::vec![0u8;61454],std::vec![0u8;61450],writer);
    proof {
        if writer@ {writer_row::<P,D>(idx,gen,st,a,p,frame@);}
    }
    let (stage,record,inner)=run.split();
    (stage,record,BoundConfirmation{inner,owner:Ghost(a)})
}

pub open spec fn confirm_event<P:PublicPort,D:Hash>(idx:Seq<Address>,gen:net::Generator<P>,st:net::State<P>,
    a:Address,receipt:Seq<u8>)->(net::State<P>,s::Public,Seq<joint::PrivateReply>) {
    eager::world::<P,D>(idx,gen)(st,seq![],s::Action::Confirm(a,transferred(receipt)),((),seq![]))
}
// The generator is never called for these receipt commands. The normalized
// rows in the source postconditions apply with any host signal and coin.
pub proof fn receipt_inputs<P:PublicPort,D:Hash>(idx:Seq<Address>,gen:net::Generator<P>,st:net::State<P>,
    a:Address,p:j::Policy,receipt:Seq<u8>,b:Seq<u8>,c:net::Coin)
    ensures eager::world::<P,D>(idx,gen)(st,b,s::Action::Receive(a,p,deferred()),c)
                ==receiver::<P,D>(idx,gen,st,a,p),
            eager::world::<P,D>(idx,gen)(st,b,s::Action::Confirm(a,transferred(receipt)),c)
                ==confirm_event::<P,D>(idx,gen,st,a,receipt),
{}
proof fn consume_digest<D:Hash>(frame:Seq<u8>)
    ensures service::consume(digest_frame::<D>(frame))==digest_frame::<D>(frame),
{
    let head=offer::word_bytes(32);let digest=digest_frame::<D>(frame);
    assert(digest.take(4) =~= head);
    assert(offer::word(digest,0)==offer::word(head,0));
    assert(offer::word(offer::word_bytes(32),0)==32) by(compute);
    assert(digest.take(36) =~= digest);
}
// A Confirm is a separately chosen action. At phase four it is refused, even
// after private delivery. A subsequent public EOF probe enables confirmation.
pub fn confirm<I:Io,J:Io,P:PublicPort,D:Hash>(held:BoundConfirmation<I,J>,Ghost(a):Ghost<Address>,
    Ghost(l):Ghost<application::State>,
    Ghost(idx):Ghost<Seq<Address>>,Ghost(gen):Ghost<net::Generator<P>>,Ghost(st):Ghost<net::State<P>>)
    ->(out:(bool,J))
    requires a==held.address(),held.cap().eligible(),held.cap().frame().len()==61474,
        l.1==idx && net::related::<P>(l,st),public_frames::faithful(l.0,l.2),reader::well_formed(l.0),
        order::exact(l.2,a.socket as nat),
        a.socket<idx.len() && idx[a.socket as int]==a && a.socket<st.1.0.seen.len(),
        a.socket<st.1.0.cursors.len(),st.1.0.cursors[a.socket as int].phase==4,
        st.1.0.pending.contains_key(addressed::key(a)) && st.1.0.pending[addressed::key(a)].2==Some(held.cap().frame()),
    ensures ({
        let receipt=digest_frame::<D>(held.cap().frame());let k=addressed::key(a);
        let read=s::Public::Read(routing::Read{address:a.socket as nat,budget:1},routing::Answer::Bytes(seq![],true));
        let ended=(st.0,(ideal::ingest(st.1.0,read),st.1.1));
        let (next,event,delivered)=confirm_event::<P,D>(idx,gen,ended,a,receipt);
        &&& confirm_event::<P,D>(idx,gen,st,a,receipt)==(st,s::Public::Delivery(delivery::Public::Refused(a)),seq![])
        &&& s::advance::<D>(l.0,idx,l.2,seq![],s::Action::Read(order::probe(a.socket as nat)))==
            s::log(order::finish_cursor(l.2,a.socket as nat),seq![],read,seq![])
        &&& out.0 ==> out.1.received()==held.cap().sockets().1.received()+receipt
            && event==s::Public::Confirmation(a,receipt,true) && delivered==seq![]
            && next.0==st.0 && !next.1.0.pending.contains_key(k)
            && confirm_event::<P,D>(idx,gen,next,a,receipt)==(next,s::Public::Delivery(delivery::Public::Refused(a)),seq![])
    }),
{
    proof {
        consume_digest::<D>(held.cap().frame());
        order::eof::<D>(l.0,idx,l.2,a.socket as nat,seq![],order::probe(a.socket as nat));
    }
    held.inner.confirm::<D>()
}
}
