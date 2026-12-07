// Independent production initiators and responders, paired only by the flights
// passed from the writer's output to the other endpoint's typed reader.
use vstd::prelude::*;
extern crate alloc;
use alloc::{vec,vec::Vec};
use crate::{noise_nk as nk, noise_encoding, composition::Transport, freshness::Nonces, handshake::Endpoint};
use nk::{Channel, Primitives, Secret};

verus! {
pub open spec fn primitive_laws<P:Primitives>() -> bool {
    &&& forall|s:Seq<u8>| s.len()==32 ==> #[trigger] P::public_model(s).len()==32
    &&& forall|s:Seq<u8>| #[trigger] P::sha(s).len()==32
    &&& forall|a:Seq<u8>,b:Seq<u8>| a.len()==32 && b.len()==32 ==>
        #[trigger] P::dh_model(a,P::public_model(b)) == P::dh_model(b,P::public_model(a))
    &&& forall|k:Seq<u8>,ad:Seq<u8>,m:Seq<u8>| k.len()==32 && m.len()<=65519 ==>
        #[trigger] P::open_model(k,0,ad,P::seal_model(k,0,ad,m))==Some(m)
}

// Re-orient one real write_relation for its honest peer. Neither CK nor
// transcript equality after this step is a premise.
proof fn honest_flight<P:Primitives>(ck:Seq<u8>,h:Seq<u8>,a:Seq<u8>,b:Seq<u8>,packet:Seq<u8>,
    next:Seq<u8>,hash:Seq<u8>)
    requires primitive_laws::<P>(),a.len()==32,b.len()==32,packet.len()==48,
        nk::write_relation::<P>(ck,h,a,P::public_model(b),packet,next,hash),
    ensures nk::read_relation::<P>(ck,h,b,packet,next,hash), nk::accepts_packet::<P>(ck,h,b,packet),
            packet.take(32)==P::public_model(a),
{
    let shared=P::dh_model(a,P::public_model(b)).unwrap();
    let key=nk::hkdf_second::<P>(ck,shared);
    let e=P::public_model(a);
    let ad=P::sha(h+e);
    let tag=P::seal_model(key,0,ad,Seq::empty());
    assert(packet==e+tag);
    assert(e.len()==32);
    assert(packet.take(32) =~= e);
    assert(packet.subrange(32,48) =~= tag);
    assert(P::dh_model(b,e)==Some(shared));
    assert(key.len()==32);
    assert(P::open_model(key,0,ad,tag)==Some(Seq::<u8>::empty()));
}

pub struct Opening<P:Primitives> { initiator:nk::Initiator<P>, responder:nk::Responder<P>, first:[u8;48] }
impl<P:Primitives> Opening<P> {
    pub closed spec fn valid(&self)->bool {
        let i=self.initiator; let r=self.responder;
        &&& i.session()==r.session() && i.first()==self.first@ && i.ephemeral().len()==32 && r.private().len()==32
        &&& r.session().key@==P::public_model(r.private())
        &&& nk::write_relation::<P>(r.chaining(),r.transcript_hash(),i.ephemeral(),r.session().key@,
                self.first@,i.chaining(),i.transcript_hash())
    }
    pub closed spec fn flight(&self)->Seq<u8> {self.first@}
    pub fn packet(&self)->(packet:[u8;48])
        ensures packet@==self.flight(),
    { self.first }
    pub fn start(client:P,mut service:P,seed:&[u8;32],binding:&[u8;32])->(out:Option<Self>)
        ensures out matches Some(v) ==> v.valid() && v.initiator_session().binding==*binding
            && v.initiator_session().key@==P::public_model(seed@),
    {
        let secret=service.import(seed);
        let public=service.public(&secret);
        let responder=nk::responder(service,secret,binding);
        let mut first=[0u8;48];
        let initiator=nk::initiate(client,&public,binding,&mut first)?;
        assert(initiator.session().key@ =~= responder.session().key@);
        assert(initiator.session().key==responder.session().key);
        assert(initiator.session()==responder.session());
        assert(responder.private().len()==32);
        assert(initiator.ephemeral().len()==32);
        assert(nk::write_relation::<P>(responder.chaining(),responder.transcript_hash(),initiator.ephemeral(),
                responder.session().key@,first@,initiator.chaining(),initiator.transcript_hash()));
        Some(Self{initiator,responder,first})
    }
    pub closed spec fn initiator_session(&self)->crate::handshake::Session {self.initiator.session()}

    pub fn respond(self)->(reply:Option<Answer<P>>)
        requires self.valid(),primitive_laws::<P>(),
        ensures reply matches Some(a) ==> a.valid() && a.session()==self.initiator_session() && a.first()==self.flight(),
    {
        let ghost r=self.responder; let ghost i=self.initiator;
        let mut second=[0u8;48];
        let server=nk::finish_responder(self.responder,&self.first,&mut second)?;
        let ghost (ck1,h1,e,ck2,h2)=choose|ck1:Seq<u8>,h1:Seq<u8>,e:Seq<u8>,ck2:Seq<u8>,h2:Seq<u8>|
            e.len()==32 && nk::read_relation::<P>(r.chaining(),r.transcript_hash(),r.private(),self.first@,ck1,h1)
            && nk::write_relation::<P>(ck1,h1,e,self.first@.take(32),second@,ck2,h2)
            && server.send_key()==nk::hkdf_second::<P>(ck2,Seq::empty()) && server.receive_key()==nk::hkdf_first::<P>(ck2,Seq::empty());
        proof {
            honest_flight::<P>(r.chaining(),r.transcript_hash(),i.ephemeral(),r.private(),self.first@,i.chaining(),i.transcript_hash());
            noise_encoding::received_packet_refines_schedule::<P>(r.chaining(),r.transcript_hash(),r.private(),self.first@,i.chaining(),i.transcript_hash());
            noise_encoding::received_packet_refines_schedule::<P>(r.chaining(),r.transcript_hash(),r.private(),self.first@,ck1,h1);
            assert(ck1==i.chaining() && h1==i.transcript_hash());
            honest_flight::<P>(ck1,h1,e,i.ephemeral(),second@,ck2,h2);
        }
        Some(Answer{initiator:self.initiator,server,second,ck:Ghost(ck2),h:Ghost(h2)})
    }
}

pub struct Answer<P:Primitives> { initiator:nk::Initiator<P>,server:Channel<P>,second:[u8;48],ck:Ghost<Seq<u8>>,h:Ghost<Seq<u8>> }
impl<P:Primitives> Answer<P> {
    pub closed spec fn session(&self)->crate::handshake::Session {self.initiator.session()}
    pub closed spec fn first(&self)->Seq<u8> {self.initiator.first()}
    pub closed spec fn valid(&self)->bool {
        let i=self.initiator; let s=self.server;
        &&& s.session()==i.session() && s.endpoint()==Endpoint::Server && s.transcript()==seq![i.first(),self.second@]
        &&& !s.failed() && !s.send_used() && !s.receive_used()
        &&& s.send_key()==nk::hkdf_second::<P>(self.ck@,Seq::empty()) && s.receive_key()==nk::hkdf_first::<P>(self.ck@,Seq::empty())
        &&& nk::read_relation::<P>(i.chaining(),i.transcript_hash(),i.ephemeral(),self.second@,self.ck@,self.h@)
        &&& nk::accepts_packet::<P>(i.chaining(),i.transcript_hash(),i.ephemeral(),self.second@)
    }
    pub closed spec fn flight(&self)->Seq<u8> {self.second@}
    pub fn packet(&self)->(packet:[u8;48])
        ensures packet@==self.flight(),
    { self.second }
    pub fn complete(self)->(pair:Pair<P>)
        requires self.valid(),primitive_laws::<P>(),
        ensures pair.valid(), pair.stage()==Phase::Request, pair.session()==self.session(),
            pair.client().transcript()==seq![self.first(),self.flight()], pair.server().transcript()==pair.client().transcript(),
    {
        let ghost i=self.initiator;
        let c=nk::finish_initiator(self.initiator,&self.second).unwrap();
        proof {
            let (ck,h)=choose|ck:Seq<u8>,h:Seq<u8>| nk::read_relation::<P>(i.chaining(),i.transcript_hash(),i.ephemeral(),self.second@,ck,h)
                && c.send_key()==nk::hkdf_first::<P>(ck,Seq::empty()) && c.receive_key()==nk::hkdf_second::<P>(ck,Seq::empty());
            noise_encoding::received_packet_refines_schedule::<P>(i.chaining(),i.transcript_hash(),i.ephemeral(),self.second@,ck,h);
            noise_encoding::received_packet_refines_schedule::<P>(i.chaining(),i.transcript_hash(),i.ephemeral(),self.second@,self.ck@,self.h@);
            assert(ck==self.ck@);
            assert(c.send_key().len()==32 && c.receive_key().len()==32);
        }
        Pair{client:c,server:self.server,phase:Phase::Request,flight:Ghost(None)}
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Phase {Request, RequestOnWire, Response, ResponseOnWire, Done, Failed}
pub struct Pair<P:Primitives> {client:Channel<P>,server:Channel<P>,phase:Phase,flight:Ghost<Option<(Seq<u8>,Seq<u8>)>>}
impl<P:Primitives> Pair<P> {
    pub closed spec fn client(&self)->Channel<P> {self.client}
    pub closed spec fn server(&self)->Channel<P> {self.server}
    pub closed spec fn session(&self)->crate::handshake::Session {self.client.session()}
    pub closed spec fn stage(&self)->Phase {self.phase}
    pub closed spec fn on_wire(&self)->Option<(Seq<u8>,Seq<u8>)>{self.flight@}
    pub closed spec fn valid(&self)->bool {
        let c=self.client;let s=self.server;
        &&& crate::handshake::matching(c,s) && c.send_key()==s.receive_key() && s.send_key()==c.receive_key()
        &&& c.send_key().len()==32 && s.send_key().len()==32
        &&& self.phase!=Phase::Failed ==> !c.failed() && !s.failed()
        &&& self.phase==Phase::Request ==> !c.send_used() && !s.receive_used() && !s.send_used() && !c.receive_used()
        &&& self.phase==Phase::RequestOnWire ==> c.send_used() && !s.receive_used() && !s.send_used() && !c.receive_used()
        &&& self.phase==Phase::Response ==> c.send_used() && s.receive_used() && !s.send_used() && !c.receive_used()
        &&& self.phase==Phase::ResponseOnWire ==> c.send_used() && s.receive_used() && s.send_used() && !c.receive_used()
        &&& self.phase==Phase::Done ==> c.send_used() && s.receive_used() && s.send_used() && c.receive_used()
        &&& if self.phase==Phase::RequestOnWire || self.phase==Phase::ResponseOnWire {
            self.flight@ matches Some((plain,cipher)) && plain.len()<=65519 && cipher.len()==plain.len()+16 &&
                cipher==P::seal_model(if self.phase==Phase::RequestOnWire {c.send_key()} else {s.send_key()},0,Seq::empty(),plain)
        } else {self.flight@.is_none()}
    }
    pub fn into_channels(self)->(out:(Channel<P>,Channel<P>))
        requires self.valid(),self.stage()==Phase::Request,
        ensures out.0==self.client(),out.1==self.server(), crate::handshake::matching(out.0,out.1),
            out.0.send_key()==out.1.receive_key() && out.1.send_key()==out.0.receive_key(),
            out.0.send_counter()==0 && out.0.receive_counter()==0 && out.1.send_counter()==0 && out.1.receive_counter()==0,
    {
        proof {self.client.handoff_counters();self.server.handoff_counters();}
        (self.client,self.server)
    }
    pub open spec fn stable_keys(&self,before:&Self)->bool {
        self.session()==before.session() && self.client().transcript()==before.client().transcript()
            && self.client().send_key()==before.client().send_key() && self.server().send_key()==before.server().send_key()
    }
    pub fn send(&mut self,plain:&[u8])->(out:Option<Vec<u8>>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).stable_keys(old(self)),
            out.is_some()==((old(self).stage()==Phase::Request || old(self).stage()==Phase::Response) && plain.len()<=65519),
            out matches Some(v) ==> final(self).on_wire()==Some((plain@,v@)) && v.len()==plain.len()+16 &&
                final(self).stage()==if old(self).stage()==Phase::Request {Phase::RequestOnWire} else {Phase::ResponseOnWire},
            out.is_none() ==> *final(self)==*old(self),
    {
        if !matches!(self.phase,Phase::Request|Phase::Response) || plain.len()>65519 {return None;}
        let request=matches!(self.phase,Phase::Request);
        let sender=if request {&mut self.client} else {&mut self.server};
        let mut cipher=vec![0u8;plain.len()+16];
        proof {sender.packet_operations(cipher@,plain@);}
        let n=sender.seal_once(plain,&mut cipher).unwrap();
        proof {sender.packet_operations(cipher@,plain@); old(self).client.packet_operations(cipher@,plain@);
            old(self).server.packet_operations(cipher@,plain@); assert(cipher@.take(n as int) =~= cipher@);}
        self.flight=Ghost(Some((plain@,cipher@)));
        self.phase=if request {Phase::RequestOnWire} else {Phase::ResponseOnWire};
        Some(cipher)
    }
    pub fn open(&mut self,packet:&[u8])->(out:Option<Vec<u8>>)
        requires old(self).valid(),primitive_laws::<P>(),
        ensures final(self).valid(),final(self).stable_keys(old(self)),
            if old(self).stage()==Phase::RequestOnWire || old(self).stage()==Phase::ResponseOnWire {
                let (plain,cipher)=old(self).on_wire().unwrap();
                let key=if old(self).stage()==Phase::RequestOnWire {old(self).client().send_key()} else {old(self).server().send_key()};
                &&& packet@==cipher ==> (out matches Some(v) && v@==plain)
                &&& out matches Some(v) ==> P::open_model(key,0,Seq::empty(),packet@)==Some(v@)
                &&& final(self).stage()==if out.is_none() {Phase::Failed}
                    else if old(self).stage()==Phase::RequestOnWire {Phase::Response} else {Phase::Done}
            } else {out.is_none() && *final(self)==*old(self)},
    {
        if !matches!(self.phase,Phase::RequestOnWire|Phase::ResponseOnWire) {return None;}
        let request=matches!(self.phase,Phase::RequestOnWire);
        self.phase=Phase::Failed;
        self.flight=Ghost(None);
        if packet.len()<16 || packet.len()>65535 {return None;}
        let receiver=if request {&mut self.server} else {&mut self.client};
        let mut plain=vec![0u8;packet.len()-16];
        proof {receiver.packet_operations(packet@,plain@);}
        let n=receiver.open_once(packet,&mut plain).ok()?;
        assert(plain@.take(n as int) =~= plain@);
        self.phase=if request {Phase::Response} else {Phase::Done};
        Some(plain)
    }
}
}
