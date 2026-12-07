//! Socket-owning comparison handshake and checked enrollment.
use alloc::{vec,vec::Vec};
use crate::{addressed::Address,client,issued,registry::Exchange,server};
use confined_boundary::{effects::{self,Io},handshake::Session,noise_nk::{Channel,Handshake,Primitives},policy};
#[cfg(verus_keep_ghost)] use confined_boundary::composition::Transport;
use vstd::prelude::*;

verus! {
pub struct Witness {session:Session,nonce:[u8;32],offer:Vec<u8>,first:[u8;48],second:[u8;48]}
impl Witness {
    pub closed spec fn session(&self)->Session {self.session}
    pub closed spec fn document(&self)->Seq<u8> {self.offer@}
    pub closed spec fn nonce(&self)->[u8;32] {self.nonce}
    pub closed spec fn flights(&self)->Seq<Seq<u8>> {seq![self.first@,self.second@]}
    pub open spec fn same(&self,b:&Self)->bool {
        self.session()==b.session() && self.nonce()==b.nonce() && self.document()==b.document() && self.flights()==b.flights()
    }
    fn agrees(&self,b:&Self)->(ok:bool) ensures ok==self.same(b) {
        let ok=policy::same_bytes(&self.session.key,&b.session.key) && policy::same_bytes(&self.session.binding,&b.session.binding)
            && policy::same_bytes(&self.nonce,&b.nonce) && policy::same_bytes(&self.offer,&b.offer)
            && policy::same_bytes(&self.first,&b.first) && policy::same_bytes(&self.second,&b.second);
        proof {
            if ok {assert(self.session.key =~= b.session.key);assert(self.session.binding =~= b.session.binding);
                assert(self.nonce =~= b.nonce);assert(self.flights() =~= b.flights());}
            if self.same(b){assert(self.flights()[0]==b.flights()[0]);assert(self.flights()[1]==b.flights()[1]);}
        }
        ok
    }
}
pub struct ClientPeer<I:Io,P:Primitives>{io:I,client:client::Established<Channel<P>>,w:Witness}
pub struct ServicePeer<I:Io,P:Primitives>{io:I,server:issued::Ready<P>,w:Witness}
impl<I:Io,P:Primitives> ClientPeer<I,P> {
    pub closed spec fn witness(&self)->Witness {self.w}
    pub closed spec fn socket(&self)->I {self.io}
    pub closed spec fn channel(&self)->client::Established<Channel<P>> {self.client}
    pub closed spec fn valid(&self)->bool {
        self.client.valid() && self.client.transport().session()==self.w.session() && self.client.transport().transcript()==self.w.flights()
        && self.client.approval().max_request==16392 && self.client.approval().max_response==61440
    }
}
impl<I:Io,P:Primitives> ServicePeer<I,P> {
    pub closed spec fn witness(&self)->Witness {self.w}
    pub closed spec fn socket(&self)->I {self.io}
    pub closed spec fn channel(&self)->issued::Ready<P> {self.server}
    pub closed spec fn valid(&self)->bool {
        self.server.transport().session()==self.w.session() && self.server.transport().transcript()==self.w.flights()
        && self.server.request_limit()==16392 && self.server.response_limit()==61440
    }
}
pub fn connect<I:Io,P:Primitives,C:client::Primitives<Handshake=Handshake<P>>>(mut io:I,check:&mut C,
    expected:policy::Policy,nonce:[u8;32])->(out:Option<ClientPeer<I,P>>)
    ensures out matches Some(p) ==> {
        let w=p.witness();
        &&& p.valid() && w.nonce()==nonce && client::approval_matches::<C>(expected,w.document(),&nonce,p.channel().approval())
        &&& p.socket().observed()==io.observed()+effects::frame(nonce@)+effects::frame(w.flights()[0])
        &&& p.socket().received()==io.received()+effects::frame(w.document())+effects::frame(w.flights()[1])
    },
{
    let ghost incoming=io.received();let ghost outgoing=io.observed();
    if effects::write_frame(&mut io,&nonce,32).is_err(){return None;}
    let mut buffer=vec![0u8;16560];
    let n=match effects::read_frame(&mut io,buffer.as_mut_slice(),16560){Ok(n)=>n,Err(_)=>return None};
    assert(io.received()==incoming+effects::frame(buffer@.take(n as int)));
    let mut offer=Vec::new();offer.extend_from_slice(&buffer[..n]);
    assert(offer@ =~= buffer@.take(n as int));
    let mut first=[0u8;48];
    let a=client::approve(check,expected,&nonce,&offer,&mut first)?;
    proof {client::accepted_binding::<C>(expected,offer@,&nonce,a,first@);}
    let session=a.public_session();
    if effects::write_frame(&mut io,&first,48).is_err(){return None;}
    let mut second=[0u8;48];
    assert(io.received()==incoming+effects::frame(offer@));
    let size=match effects::read_frame(&mut io,&mut second,48){Ok(n)=>n,Err(_)=>return None};
    if size!=48{return None;}
    assert(second@.take(48) =~= second@);
    let c=a.finish(&second)?;
    if c.limits()!=(16392,61440){return None;}
    proof {
        assert(c.transport().transcript()==seq![first@,second@]);
        assert(c.transport().session()==session);
        assert(io.observed()==outgoing+effects::frame(nonce@)+effects::frame(first@));
        assert(io.received()==incoming+effects::frame(offer@)+effects::frame(second@));
    }
    Some(ClientPeer{io,client:c,w:Witness{nonce,offer,first,second,session}})
}
pub fn accept<I:Io,P:Primitives,S:server::Primitives<Handshake=Handshake<P>>>(mut socket:I,
    primitives:&mut S,deployment:&[[u8;32];4])->(out:Option<ServicePeer<I,P>>)
    ensures out matches Some(p) ==> {
        let w=p.witness();
        &&& p.valid() && S::issued(w.document().skip(176),w.session().binding)
        &&& p.socket().observed()==socket.observed()+effects::frame(w.document())+effects::frame(w.flights()[1])
        &&& p.socket().received()==socket.received()+effects::frame(w.nonce()@)+effects::frame(w.flights()[0])
    },
{
    let io=&mut socket;
    let(q,r)=(16392u32,61440u32);let max_offer=16560usize;
    // QUALIFIED_SERVICE_HANDSHAKE
    Some(ServicePeer{io:socket,server:ready,w:Witness{nonce,offer,first,second,session}})
}

pub struct Route<I:Io,J:Io>{client:I,service:J,address:Address,accepted:bool,frame:Vec<u8>,spent:bool}
impl<I:Io,J:Io> Route<I,J>{
    pub closed spec fn sockets(&self)->(I,J){(self.client,self.service)}
    pub closed spec fn owner(&self)->Address{self.address}
    pub closed spec fn admitted(&self)->bool{self.accepted}
    pub closed spec fn wire(&self)->Seq<u8>{self.frame@}
    pub closed spec fn spent(&self)->bool{self.spent}
    pub fn transfer(&mut self,received:&mut[u8])->(ok:bool)
        ensures final(self).owner()==old(self).owner() && final(self).wire()==old(self).wire() && final(self).spent(),
            !old(self).admitted() || old(self).spent() || old(received)@.len()!=old(self).wire().len() ==>
                !ok && final(self).sockets()==old(self).sockets(),
            ok ==> final(received)@==old(self).wire()
                && final(self).sockets().0.observed()==old(self).sockets().0.observed()+old(self).wire()
                && final(self).sockets().1.received()==old(self).sockets().1.received()+old(self).wire(),
    {
        let used=self.spent;
        self.spent=true;
        if used || !self.accepted || received.len()!=self.frame.len(){return false;}
        if !self.client.write_all(&self.frame) || !self.client.flush() || !self.service.read_exact(received){return false;}
        assert(received@.take(received.len() as int) =~= received@);
        policy::same_bytes(received,&self.frame)
    }
    pub fn address(&self)->(a:Address) ensures a==self.owner() {self.address}
    pub fn admitted_request(&self)->(b:bool) ensures b==self.admitted(){self.accepted}
}
pub fn enroll<I:Io,J:Io,P:Primitives>(x:&mut Exchange<P>,context:usize,attempt:usize,c:ClientPeer<I,P>,s:ServicePeer<J,P>,body:&[u8])
    ->(out:Option<Route<I,J>>)
    requires old(x).valid(),old(x).requests().len()<usize::MAX,c.valid(),s.valid(),
    ensures out.is_some()==c.witness().same(&s.witness()),out.is_none() ==> *final(x)==*old(x),
        out matches Some(route) ==> {
            let a=route.owner();
            &&& final(x).valid() && a.socket==old(x).requests().len() && a.context==context && a.attempt==attempt
            &&& !route.spent()
            &&& (final(x).queued(a) matches Some(o) ==> route.wire()==o.frame())
            &&& route.sockets()==(c.socket(),s.socket()) && final(x).queued(a).is_some()==route.admitted()
            &&& final(x).queued(a) matches Some(o) ==> o.session()==s.channel() && o.owner()==a && o.original()==confined_boundary::packet_game::request(crate::submission::id(),body@)
        },
{
    if !c.w.agrees(&s.w){return None;}
    let (address,accepted)=x.enroll(context,attempt,c.client,s.server,body);

    let mut frame=Vec::new();
    if let Some(bytes)=x.request_wire(address){frame.extend_from_slice(bytes);}
    Some(Route{client:c.io,service:s.io,address,accepted,frame,spent:false})
}
}
