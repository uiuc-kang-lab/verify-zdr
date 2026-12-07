use alloc::{vec, vec::Vec};
use core::marker::PhantomData;
use vstd::prelude::*;
use crate::{client, composition::Transport, effects::Hash, handshake::{Crypto, Endpoint, Session},
    issuer::{Issuer, Return}, nitro_client::{Attested, Authority, Initiator}, noise::Noise,
    noise_nk::{self as nk, Primitives}, observer::Route, offer, policy, provider::Provider,
    server, causal_participant::{Chunk, Stream}};

verus! {
// Both endpoints use the same digest implementation for the public binding.
pub struct SharedHash<N: Initiator> { marker: PhantomData<N> }
impl<N: Initiator> Hash for SharedHash<N> {
    open spec fn digest(bytes: Seq<u8>) -> [u8;32] { N::digest(bytes) }
    fn sha256(bytes: &[u8]) -> [u8;32] { N::sha256(bytes) }
}

type Engine<P,N> = Noise<P,SharedHash<N>>;
type Issuing<P,J,A,N> = Provider<Engine<P,N>,J,A,N>;
pub type Peer<A,N> = Attested<A,N>;

// The enrollment endpoint owns the suspended server and exposes the offer for transport.
pub struct Opened<P: Primitives> {
    server: server::Started<nk::Handshake<P>>, id: usize, nonce: [u8;32],
    deployment: [[u8;32];4], offer: Vec<u8>, report: Ghost<Return>,
}
impl<P: Primitives> Opened<P> {
    pub closed spec fn id(&self) -> usize { self.id }
    pub closed spec fn draw(&self) -> [u8;32] { self.nonce }
    pub closed spec fn returned(&self) -> Return { self.report@ }
    pub closed spec fn bytes(&self) -> Seq<u8> { self.offer@ }
    pub fn public_offer(&self) -> (offer: &[u8]) ensures offer@ == self.bytes() { &self.offer }
    pub closed spec fn valid<J:Issuer,A:Authority,N:Initiator>(&self) -> bool {
        let c = self.report@.issue.offered.claim;
        &&& self.report@.observed::<J,A>() && c.context == self.id && c.challenge == self.nonce
        &&& self.server.valid() && self.server.encoded(self.offer@)
        &&& server::bound::<Issuing<P,J,A,N>>(self.server,&self.nonce,&self.deployment,c.request,c.response)
        &&& self.server.session() == (Session { key:c.key, binding:c.binding })
        &&& self.offer@.skip(176) == self.report@.issue.offered.bytes@.skip(176)
    }
}

/// Trusted enrollment. The issuer's provisioned context names this owner.
pub fn issue<P:Primitives,J:Issuer,A:Authority,N:Initiator>(
    mut backend: Issuing<P,J,A,N>, owner: Route, challenge: &[u8;32],
) -> (out: Option<Opened<P>>)
    requires backend.pending is None, backend.returned@ is None,
    ensures out matches Some(h) ==> {
        &&& !owner.to_service && owner.id == backend.configuration.context && h.id() == owner.id
        &&& h.valid::<J,A,N>() && h.draw() == *challenge
        &&& h.returned().before == backend.issuer.activity()
    },
{
    if owner.to_service || owner.id != backend.configuration.context { return None; }
    backend.configuration.nonce = *challenge;
    let request = backend.configuration;
    let state = server::start_observed(&mut backend, challenge, &request.fields, request.req, request.rsp)?;
    let n = state.offer_length();
    let mut bytes = vec![0u8; n];
    if !state.encode(&mut bytes) { return None; }
    let ghost report = backend.returned@.unwrap();
    Some(Opened {server:state, id:owner.id, nonce:*challenge, deployment:request.fields,
        offer:bytes, report:Ghost(report)})
}

pub struct Handle<P:Primitives> {
    server:server::Started<nk::Handshake<P>>, id:usize, report:Ghost<Return>,
}
impl<P:Primitives> Handle<P> {
    pub closed spec fn id(&self) -> usize { self.id }
    pub closed spec fn returned(&self) -> Return { self.report@ }
    pub closed spec fn session(&self) -> Session { self.server.session() }
    pub closed spec fn valid(&self) -> bool {
        let c = self.report@.issue.offered.claim;
        self.server.valid() && c.context == self.id && self.session() == (Session{key:c.key,binding:c.binding})
    }
}

/// Comparison cut. The client keeps its Accepted object. The scheduler receives only Handle.
pub fn approve<P:Primitives,J:Issuer,A:Authority,N:Initiator>(
    slot: &mut Option<Opened<P>>, owner: Route, received_offer:&[u8], nonce:&[u8;32], peer:&mut Peer<A,N>,
    expected:policy::Policy, first:&mut [u8;48],
) -> (out:Option<(Handle<P>,client::Accepted<N::Handshake>)>)
    requires *old(slot) matches Some(h) ==> h.valid::<J,A,N>(),
    ensures
        (old(slot).is_none() || owner.to_service || owner.id!=old(slot).unwrap().id()) ==>
            *final(slot)==*old(slot) && out.is_none(),
        (old(slot).is_some() && !owner.to_service && owner.id==old(slot).unwrap().id()) ==> final(slot).is_none(),
        out matches Some((h,c)) ==> {
            let opened=old(slot).unwrap();
            &&& old(slot).is_some() && !owner.to_service && owner.id == opened.id() && h.id() == owner.id
            &&& received_offer@ == opened.bytes() && *nonce == opened.draw()
            &&& h.valid() && h.returned() == opened.returned() && h.session() == c.session()
            &&& c.valid() && c.first() == final(first)@
            &&& client::accepted::<Peer<A,N>>(expected,received_offer@,nonce,c,final(first)@)
        },
{
    let id=match slot.as_ref() { Some(h)=>h.id, None=>return None };
    if owner.to_service || owner.id != id {return None;}
    let opened=slot.take().unwrap();
    if !crate::same_digest(nonce,&opened.nonce)
        || !policy::same_bytes(received_offer,&opened.offer) { return None; }
    let accepted = client::approve(peer,expected,nonce,received_offer,first)?;
    proof {
        assert(*nonce =~= opened.nonce);
        client::accepted_binding::<Peer<A,N>>(expected,received_offer@,nonce,accepted,first@);
        client::accepted_first::<Peer<A,N>>(expected,received_offer@,nonce,accepted,first@);
        let c = opened.report@.issue.offered.claim;
        server::offered_binding::<Issuing<P,J,A,N>>(opened.server,&opened.nonce,&opened.deployment,
            c.request,c.response,opened.offer@);
        server::opened_fields::<Issuing<P,J,A,N>>(opened.server,&opened.nonce,&opened.deployment,
            c.request,c.response,opened.offer@);
        let d = accepted.approval().deployment;
        assert(d@[0] =~= opened.deployment@[0]);
        assert(d@[1] =~= opened.deployment@[1]);
        assert(d@[2] =~= opened.deployment@[2]);
        assert(d@[3] =~= opened.deployment@[3]);
        assert(d@ =~= opened.deployment@);
        assert(expected.deployment@ =~= d@);
        assert(crate::preimage::deployment_input(expected.deployment) == crate::preimage::deployment_input(&opened.deployment));

        assert(accepted.session().key =~= opened.server.session().key);
        assert(accepted.session().binding == opened.server.session().binding);
        assert(accepted.session() == opened.server.session());
        assert(*nonce == opened.nonce);
    }
    Some((Handle{server:opened.server,id:opened.id,report:opened.report},accepted))
}

// Private transport remains attached to the exact public stream it produced.
pub struct Reply<P:Primitives> { stream:Stream, transport:nk::Channel<P>, report:Ghost<Return> }
impl<P:Primitives> Reply<P> {
    pub closed spec fn owner(&self) -> Route { self.stream.owner() }
    pub closed spec fn wire(&self) -> Seq<u8> { self.stream.wire() }
    pub closed spec fn at(&self) -> nat { self.stream.at() }
    pub closed spec fn halted(&self) -> bool { self.stream.halted() }
    pub closed spec fn channel(&self) -> nk::Channel<P> { self.transport }
    pub closed spec fn returned(&self) -> Return { self.report@ }
    pub open spec fn attached(&self, r:Return, first:Seq<u8>) -> bool {
        let t=self.channel(); let c=r.issue.offered.claim;
        &&& self.returned()==r && self.owner()==(Route{id:c.context,to_service:false})
        &&& t.session()==(Session{key:c.key,binding:c.binding}) && t.endpoint()==Endpoint::Server
        &&& t.transcript().len()==2 && t.transcript()[0]==first
        &&& self.wire()==offer::word_bytes(48)+t.transcript()[1]
        &&& t.transcript()[1].len()==48 && t.sent().len()==0 && t.received().len()==0
    }
}

/// Take an addressed first frame after arrival. A foreign route cannot consume the handle.
pub(crate) fn receive<P:Primitives>(slot:&mut Option<Handle<P>>, route:Route, first:&[u8]) -> (out:Option<Reply<P>>)
    requires *old(slot) matches Some(h) ==> h.valid(),
    ensures
        (old(slot).is_none() || route.to_service || route.id != old(slot).unwrap().id()) ==>
            *final(slot)==*old(slot) && out is None,
        (old(slot).is_some() && !route.to_service && route.id == old(slot).unwrap().id()) ==> final(slot).is_none(),
        out matches Some(reply) ==> {
            &&& old(slot).is_some() && !route.to_service && old(slot).unwrap().id()==route.id
            &&& crate::causal_participant::valid_frame(first@) && reply.owner()==route
            &&& reply.at()==0 && !reply.halted()
            &&& reply.attached(old(slot).unwrap().returned(),first@.subrange(4,52))
        },
{
    let id = match slot.as_ref() { None => return None, Some(h) => h.id };
    if route.to_service || route.id != id { return None; }
    let h = slot.take().unwrap();
    if first.len()!=52 || offer::read_word(first,0)!=48 { return None; }
    let mut second=[0u8;48];
    let (transport,_,_) = h.server.finish(&first[4..], &mut second)?;
    let stream=crate::causal_participant::returned(&second,route);
    Some(Reply{stream,transport,report:h.report})
}

pub open spec fn preserved<P:Primitives>(old:Reply<P>,new:Reply<P>)->bool {
    old.owner()==new.owner() && old.wire()==new.wire() && old.channel()==new.channel() && old.returned()==new.returned()
}
impl<P:Primitives> Reply<P> {
    pub fn stop(&mut self, route:Route) -> (matched:bool)
        ensures matched==(route==old(self).owner()), preserved(*old(self),*final(self)),
            final(self).at()==old(self).at(), final(self).halted()==(matched || old(self).halted()),
    {
        let owner=self.stream.address();
        if route.id!=owner.id || route.to_service!=owner.to_service { return false; }
        self.stream.stop(); true
    }
    pub fn take(&mut self,route:Route,demand:usize) -> (out:Option<Chunk>)
        requires old(self).at()<=52,
        ensures preserved(*old(self),*final(self)), final(self).at()<=52, final(self).halted()==old(self).halted(),
            out.is_some()==(route==old(self).owner()),
            match out {
                None=>final(self).at()==old(self).at(),
                Some(Chunk::Stopped)=>old(self).halted() && final(self).at()==old(self).at(),
                Some(Chunk::Done)=>!old(self).halted() && demand>0 && old(self).at()==52 && final(self).at()==52,
                Some(Chunk::Invalid)=>!old(self).halted() && demand==0 && final(self).at()==old(self).at(),
                Some(Chunk::Data(bytes))=>!old(self).halted() && demand>0 && old(self).at()<52
                    && final(self).at()==if old(self).at()+demand<52 {old(self).at()+demand} else {52}
                    && bytes@==old(self).wire().subrange(old(self).at() as int,final(self).at() as int),
            },
    {
        let owner=self.stream.address();
        if route.id!=owner.id || route.to_service!=owner.to_service { return None; }
        Some(self.stream.take(demand))
    }
}

/// Two independently approved owners. Consuming both handles prevents duplicate enrollment.
pub struct Pair<P:Primitives> {
    left_id:usize, right_id:usize, left:Option<Handle<P>>, right:Option<Handle<P>>,
}
impl<P:Primitives> Pair<P> {
    pub closed spec fn ids(&self)->(usize,usize) { (self.left_id,self.right_id) }
    pub closed spec fn slots(&self)->(Option<Handle<P>>,Option<Handle<P>>) { (self.left,self.right) }
    pub closed spec fn valid(&self)->bool {
        self.left_id!=self.right_id
        && (self.left matches Some(h) ==> h.valid() && h.id()==self.left_id)
        && (self.right matches Some(h) ==> h.valid() && h.id()==self.right_id)
    }
    pub fn enroll(left:Handle<P>,right:Handle<P>)->(out:Option<Self>)
        requires left.valid(),right.valid(),
        ensures out.is_some()==(left.id()!=right.id()),
            out matches Some(p) ==> p.valid() && p.ids()==(left.id(),right.id())
                && p.slots()==(Some(left),Some(right)),
    {
        if left.id == right.id {return None;}
        Some(Self{left_id:left.id,right_id:right.id,left:Some(left),right:Some(right)})
    }
    pub fn first(&mut self,route:Route,frame:&[u8])->(out:Option<Reply<P>>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).ids()==old(self).ids(),
            final(self).slots().0==if !route.to_service && route.id==old(self).ids().0 {None} else {old(self).slots().0},
            final(self).slots().1==if !route.to_service && route.id==old(self).ids().1 {None} else {old(self).slots().1},
            out matches Some(r) ==> {
                let prior=if route.id==old(self).ids().0 {old(self).slots().0} else {old(self).slots().1};
                &&& prior is Some && prior.unwrap().id()==route.id && r.owner()==route
                &&& crate::causal_participant::valid_frame(frame@) && r.at()==0 && !r.halted()
                &&& r.attached(prior.unwrap().returned(),frame@.subrange(4,52))
            },
    {
        if route.id==self.left_id {receive(&mut self.left,route,frame)}
        else if route.id==self.right_id {receive(&mut self.right,route,frame)}
        else {None}
    }
    /// Revocation while waiting for the first frame consumes only the named owner.
    pub fn stop_waiting(&mut self,route:Route)->(revoked:bool)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).ids()==old(self).ids(),
            final(self).slots().0==if !route.to_service && route.id==old(self).ids().0 {None} else {old(self).slots().0},
            final(self).slots().1==if !route.to_service && route.id==old(self).ids().1 {None} else {old(self).slots().1},
            revoked==(!route.to_service && ((route.id==old(self).ids().0 && old(self).slots().0.is_some())
                || (route.id==old(self).ids().1 && old(self).slots().1.is_some()))),
    {
        if route.to_service {return false;}
        if route.id==self.left_id {self.left.take().is_some()}
        else if route.id==self.right_id {self.right.take().is_some()}
        else {false}
    }
}

/// The client receives its own delivered frame. Successful finish aligns both transcripts.
pub fn client_received<P:Primitives,C:Crypto>(peer:client::Accepted<C>,received:&[u8],Ghost(reply):Ghost<Reply<P>>)
    -> (out:Option<client::Established<C::Transport>>)
    requires peer.valid(),
    ensures out matches Some(c) ==> {
        &&& crate::causal_participant::valid_frame(received@)
        &&& c.valid() && c.approval()==peer.approval() && c.transport().session()==peer.session()
        &&& (peer.session()==reply.channel().session() && reply.attached(reply.returned(),peer.first())
            && reply.at()==52 && received@==reply.wire()) ==>
            c.transport().session()==reply.channel().session() && c.transport().transcript()==reply.channel().transcript()
    },
{
    if received.len()!=52 || offer::read_word(received,0)!=48 {return None;}
    proof {
        if reply.attached(reply.returned(),peer.first()) && received@==reply.wire() {
            assert(received@.subrange(4,52) =~= reply.channel().transcript()[1]);
            assert(seq![peer.first(),received@.subrange(4,52)] =~= reply.channel().transcript());
        }
    }
    peer.finish(&received[4..])
}
}
