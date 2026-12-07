//! Consume the confirmation capability produced by the same source delivery.
use super::*;
use crate::confirmation as early;
verus! {
pub open spec fn event<P:PublicPort,D:Hash>(idx:Seq<Address>,gen:net::Generator<P>,st:net::State<P>,a:Address,
    input:service::Input,b:Seq<u8>,c:net::Coin)->(net::State<P>,s::Public,Seq<joint::PrivateReply>) {
    early::world::<P,D>(idx,gen)(st,b,s::Action::Confirm(a,input),c)
}

// While the service input is pending, the logical confirmation stays parked.
// Its public refusal leaves the genuine reply and the addressed read cursor intact.
pub proof fn waiting<P:PublicPort,D:Hash>(idx:Seq<Address>,gen:net::Generator<P>,st:net::State<P>,a:Address,
    b:Seq<u8>,c:net::Coin)
    requires early::available(st.1.0,a),
    ensures event::<P,D>(idx,gen,st,a,deferred(),b,c)==(st,s::Public::Delivery(delivery::Public::Refused(a)),seq![]),
{}

// A successful client activation still has the delivery theorem's single reply
// in this world. The changed ideal planner handles only service confirmations.
pub proof fn client<P:PublicPort,D:Hash>(idx:Seq<Address>,gen:net::Generator<P>,st:net::State<P>,a:Address,
    p:j::Policy,b:Seq<u8>,c:net::Coin)
    ensures early::world::<P,D>(idx,gen)(st,b,s::Action::Receive(a,p,deferred()),c)
        ==receiver::<P,D>(idx,gen,st,a,p),
{}
pub fn before_eof<I:Io,J:Io,P:PublicPort,D:Hash>(held:BoundConfirmation<I,J>,Ghost(a):Ghost<Address>,
    Ghost(l):Ghost<application::State>,Ghost(st):Ghost<net::State<P>>,Ghost(gen):Ghost<net::Generator<P>>,
    Ghost(signal):Ghost<Seq<u8>>,Ghost(coin):Ghost<net::Coin>)->(result:(bool,J))
    requires held.address()==a,held.cap().eligible(),held.cap().frame().len()==61474,
        a.socket<l.1.len() && l.1[a.socket as int]==a,a.socket<st.1.0.seen.len(),
        net::related::<P>(l,st),early::available(st.1.0,a),
        st.1.0.pending[addressed::key(a)].2==Some(held.cap().frame()),
    ensures ({
        let k=addressed::key(a);let digest=digest_frame::<D>(held.cap().frame());
        let delta=result.1.received().skip(held.cap().sockets().1.received().len() as int);
        let cmd=s::Action::Confirm(a,transferred(delta));
        let (m,p,private)=event::<P,D>(l.1,gen,st,a,transferred(delta),signal,coin);
        let (left,q,delivered)=early::source_world::<D>()(l,signal,cmd,());
        &&& result.1.received()==held.cap().sockets().1.received()+delta && delta.len()<=36
        &&& result.0==(delta==digest)
        &&& {
            &&& p==q && p==s::Public::Confirmation(a,delta,result.0)
            &&& private==seq![] && delivered==seq![]
            &&& left.2.c==l.2.c && left.2.queue==l.2.queue && left.2.seen==l.2.seen
            &&& m.0==st.0 && m.1.0.cursors==st.1.0.cursors && m.1.0.writers==st.1.0.writers
            &&& m.1.0.seen==st.1.0.seen && m.1.0.pending==st.1.0.pending.remove(k)
            &&& event::<P,D>(l.1,gen,m,a,transferred(delta),signal,coin)==(m,s::Public::Delivery(delivery::Public::Refused(a)),seq![])
        }
    }),
{
    let result=held.inner.confirm::<D>();
    proof {
        let before=held.cap().sockets().1.received();
        let after=result.1.received();
        let delta=after.skip(before.len() as int);
        let frame=held.cap().frame();
        let (p,q,r)=st.1.0.pending[addressed::key(a)];
        assert(crate::returned_receipt::observation(before,after,D::digest(frame.skip(4))@,result.0));
        service::actual_read::<D>(p,transferred(delta),q,frame,before,after,result.0);
        early::transition::<P,D>(l,st,gen,s::Action::Confirm(a,transferred(delta)),signal,coin);
    }
    result
}
}
