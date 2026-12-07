//! The middle game's local record channel. Only packet bytes enter the socket.
use confined_boundary::{composition::{Failure,Handler,Transport}, effects::{Io,measured_prelude::owned},
    handshake::{Endpoint,Session},noise_nk::{Primitives,Secret},server};
use vstd::prelude::*;

verus! {
pub struct RawPacket<K:Primitives>{
    primitive:K,rx:K::Secret,tx:K::Secret,
    opens:Ghost<nat>,seals:Ghost<nat>,received:Ghost<Seq<Seq<u8>>>,sent:Ghost<Seq<Seq<u8>>>,
}
impl<K:Primitives> RawPacket<K>{
    pub closed spec fn receive_key(&self)->Seq<u8>{self.rx.view()}
    pub closed spec fn send_key(&self)->Seq<u8>{self.tx.view()}
}
impl<K:Primitives> Transport for RawPacket<K>{
    // A raw-key AEAD calculation has no handshake identity. This ghost tag is never used for issuance.
    open spec fn session(&self)->Session{arbitrary()}
    open spec fn endpoint(&self)->Endpoint{Endpoint::Server}
    open spec fn transcript(&self)->Seq<Seq<u8>>{Seq::empty()}
    open spec fn incoming(&self,c:Seq<u8>)->Option<Seq<u8>>{K::open_model(self.receive_key(),0,Seq::empty(),c)}
    open spec fn outgoing(&self,c:Seq<u8>,p:Seq<u8>)->bool{c==K::seal_model(self.send_key(),0,Seq::empty(),p)}
    closed spec fn received(&self)->Seq<Seq<u8>>{self.received@}
    closed spec fn sent(&self)->Seq<Seq<u8>>{self.sent@}
    closed spec fn record_counts(&self)->Option<(nat,nat)>{Some((self.opens@,self.seals@))}
    open spec fn exact_open(&self)->bool{true}
    open spec fn exact_seal(&self)->bool{true}

    fn open(&mut self,c:&[u8],p:&mut [u8])->(out:Result<usize,Failure>){
        if c.len()<16 || c.len()>65535 || p.len()<c.len()-16{return Err(Failure::Length);}
        let empty=[0u8;0]; assert(empty@ =~= Seq::<u8>::empty());
        proof {self.opens=Ghost(self.opens@+1);}
        let n=self.primitive.open(&self.rx,0,&empty,c,p).ok_or(Failure::Crypto)?;
        proof {assert(p@.take(n as int) =~= p@.subrange(0,n as int));self.received=Ghost(self.received@.push(p@.take(n as int)));}
        Ok(n)
    }
    fn seal(&mut self,p:&[u8],c:&mut [u8])->(out:Result<usize,Failure>){
        if p.len()>65519 || c.len()<p.len()+16{return Err(Failure::Length);}
        let empty=[0u8;0]; assert(empty@ =~= Seq::<u8>::empty());
        proof {self.seals=Ghost(self.seals@+1);}
        let n=self.primitive.seal(&self.tx,0,&empty,p,c);
        proof {assert(c@.take(n as int) =~= c@.subrange(0,n as int));self.sent=Ghost(self.sent@.push(p@));}
        Ok(n)
    }
}

pub struct RawService<K:Primitives,H:Handler>{ctx:usize,actor:owned::RecordWorker<RawPacket<K>,H>}
impl<K:Primitives,H:Handler> RawService<K,H>{
    pub closed spec fn context(&self)->usize{self.ctx}
    pub closed spec fn actor(&self)->owned::RecordWorker<RawPacket<K>,H>{self.actor}
    pub open spec fn receive(&self)->Seq<u8>{self.actor().channel().receive_key()}
    pub open spec fn send(&self)->Seq<u8>{self.actor().channel().send_key()}
    pub(crate) fn new(ctx:usize,receive:[u8;32],send:[u8;32],mut primitive:K,handler:H,request:u32,response:u32)->(v:Self)
        ensures v.context()==ctx && v.receive()==receive@ && v.send()==send@ && v.actor().producer()==handler
            && v.actor().limits()==(request,response),
    {
        let rx=primitive.import(&receive);let tx=primitive.import(&send);
        let pkt=RawPacket{primitive,rx,tx,opens:Ghost(0),seals:Ghost(0),received:Ghost(Seq::empty()),sent:Ghost(Seq::empty())};
        Self{ctx,actor:owned::RecordWorker::new(pkt,handler,request,response)}
    }

    pub fn serve<S:server::Primitives,I:Io>(self,ctx:usize,io:&mut I)->(r:owned::RecordStreamReport<'static,RawPacket<K>,H>)
        requires self.actor().producer().ready(),
        ensures crate::opaque_service_comparison::normal::<K,S>(crate::opaque_service_comparison::middle(r),self.receive(),self.send(),ctx,self.context(),self.actor().limits().0,self.actor().limits().1),
            r.source()==self.actor(),
            final(io).received()==old(io).received()+r.received() && final(io).observed()==old(io).observed()+r.sent(),
            ctx!=self.context() ==> *final(io)==*old(io) && r.returned().is_err(),
            r.request_wire() matches Some(wire) ==> ctx==self.context() && r.received()==confined_boundary::effects::frame(wire),
            r.request_plain().is_some()==(r.request_wire() matches Some(wire)
                && 25<=wire.len()<=self.actor().limits().0+25 && K::open_model(self.receive(),0,Seq::empty(),wire).is_some()
                && confined_boundary::records::request_valid(K::open_model(self.receive(),0,Seq::empty(),wire).unwrap(),self.actor().limits().0 as usize)),
            r.request_plain().is_some()==(r.after().calls()!=self.actor().producer().calls()),
            r.request_plain() matches Some(clear) ==> owned::record_invocation(self.actor(),r.request_wire().unwrap(),clear,r.after()),
            r.response_attempt().is_some()==r.request_plain().is_some(),
            r.response_attempt() matches Some((c,p)) ==> owned::record_response(self.actor(),r.request_wire().unwrap(),r.request_plain().unwrap(),r.after(),c,p)
                && c==K::seal_model(self.send(),0,Seq::empty(),p) && confined_boundary::effects::writes(c,r.sent(),61466,r.write_result(),r.write_calls()),
            r.response_attempt().is_none() ==> r.sent().len()==0 && r.write_calls().len()==0 && r.returned().is_err(),
            r.returned() matches Ok(wait) ==> wait.address()==ctx && wait.expected()==S::digest(r.response_attempt().unwrap().0),
    {
        let v=self.actor.run::<S,I>(self.ctx,ctx,io);
        proof {
            let r=crate::opaque_service_comparison::middle(v);
            let w=self.actor();
            if let Some((cipher,record))=r.attempt{
                let (out,code)=choose|out:Seq<u8>,code:confined_boundary::Completion|
                    v.after().calls()==w.producer().calls().push((r.plain.unwrap().skip(9),out,code))
                    && w.producer().allowed(r.plain.unwrap().skip(9),out,code)
                    && confined_boundary::composition::response_for(r.plain.unwrap(),out,code,record,w.limits().1 as usize);
            }
        }
        v
    }
}
}
