//! Raw replies from the measured issuer in the protected callback.
use super::*;
use crate::{Issued,Packet,Reply,Status};
#[cfg(verus_keep_ghost)]
use crate::{AnswerView,PrivateView,authentic_frame,flight,interpret,wraps};
use confined_boundary::offer;
use issued_inputs::{Cursor,Event};

verus! {
fn frame(body:&[u8])->(wire:Vec<u8>)
    requires body.len()<=u32::MAX,
    ensures wraps(wire@,body@),wire@==confined_boundary::effects::frame(body@),
{
    let mut header=[0u8;4];
    offer::write_word(&mut header,0,body.len() as u32);
    let mut wire=Vec::new();
    wire.extend_from_slice(&header);
    wire.extend_from_slice(body);
    assert(wire@ =~= header@+body@);
    assert(header@ =~= offer::word_bytes(body.len() as u32));
    assert(offer::word(wire@,0)==offer::word(header@,0));
    assert(wire@.skip(4) =~= body@);
    wire
}

fn packet(second:&[u8;48])->(p:Packet)
    ensures authentic_frame(p),flight(p)==second@,
        p.frame@==confined_boundary::effects::frame(second@),
{
    let mut point=[0u8;32];point.copy_from_slice(&second[..32]);
    let mut tag=Vec::new();tag.extend_from_slice(&second[32..]);
    assert(point@+tag@ =~= second@);
    Packet{point,tag,frame:frame(second)}
}

pub struct SecondReply {
    ctx:usize,key:[u8;32],first:[u8;48],second:[u8;48],event:Ghost<Event>,
}
impl SecondReply {
    pub closed spec fn id(&self)->usize{self.ctx}
    pub closed spec fn key(&self)->[u8;32]{self.key}
    pub closed spec fn first(&self)->[u8;48]{self.first}
    pub closed spec fn second(&self)->[u8;48]{self.second}
    pub closed spec fn event(&self)->Event{self.event@}
    pub open spec fn valid(&self)->bool {
        let e=self.event();
        &&& e.port==query_driver::Input::ResponderFlight
        &&& e.address==query_driver::Address::Session((self.id() as int+1) as u128,1)
        &&& e.value==issued_inputs::Value::Peer(self.first()@.take(32),self.first()@.skip(32))
    }
    pub fn arguments(&self)->(args:(usize,&[u8;32],&[u8;48],&[u8;48]))
        ensures (args.0,*args.1,*args.2,*args.3)==(self.id(),self.key(),self.first(),self.second()),
    { (self.ctx,&self.key,&self.first,&self.second) }
    pub fn finish(self,status:Status)->(reply:Reply)
        requires self.valid(),
        ensures interpret(self.event(),Some(reply))==match status {
            Status::Ok=>(AnswerView::Protected(self.second()@),None),
            Status::Leak(rx,tx)=>(AnswerView::External(self.second()@),Some(PrivateView::External(
                (self.id() as int+1) as u128,self.first()@,self.second()@,rx,tx))),
        },
        crate::issued_public::returned_frame(Some(reply))==Some(confined_boundary::effects::frame(self.second()@)),
    {
        assert(self.first()@.take(32)+self.first()@.skip(32) =~= self.first()@);
        Reply::Second(packet(&self.second),status)
    }
}

impl<'run,S:server::Primitives<Handshake=nk::Handshake<K>>,K:nk::Primitives,H:Handler> Mail<'run,S,K,H>{
    pub fn context_reply(&mut self,raw:&Submission<'_>)->(out:Option<Reply>)
        ensures out.is_some()==(context_shape(raw.event()) && old(self).mode() is Issue),
            out.is_none() ==> *final(self)==*old(self),
            out matches Some(reply) ==> ({
                let e=old(self).mode()->Issue_0.enrolled();
                &&& match final(self).mode() {
                    Command::Issued(ctx,body,seat,w)=>{
                        &&& interpret(raw.event(),Some(reply))==(AnswerView::Ready(body@),None)
                        &&& crate::issued_public::returned_frame(Some(reply))==Some(confined_boundary::effects::frame(body@))
                        &&& seat.address()==(ctx,e.who()) && w.address()==seat.address()
                        &&& w.prepared().valid() && w.prepared().encoded()==body@ && w.prepared().producer()==e.producer()
                        &&& raw.event().address==query_driver::Address::Context((ctx as int+1) as u128)
                        &&& raw.event().value==issued_inputs::Value::Issue(crate::issuer_submission::previous(ctx),w.prepared().origin().0@)
                    },
                    Command::Empty=>interpret(raw.event(),Some(reply))==(AnswerView::Refused,None)
                        && crate::issued_public::returned_frame(Some(reply)).is_none(),
                    _=>false,
                }
            }),
    {
        let (ctx,ch,body)=self.context(raw)?;
        let next=Cursor::NextResponder(ctx as u128+1);
        let Some(body)=body else{return Some(Reply::Context(next,Issued::Refused));};
        proof {
            let prepared=self.mode()->Issued_3.prepared();
            let (ch,d,q,r)=prepared.origin();
            server::offered_binding::<S>(prepared.start(),&ch,&d,q,r,body@);
        }
        Some(Reply::Context(next,Issued::Ready(frame(&ch),frame(&body))))
    }
    pub fn peer_reply(&mut self,raw:&Submission<'_>)->(out:Option<SecondReply>)
        requires old(self).mode() matches Command::Respond(_,o) ==> o.prepared().valid(),
        ensures out.is_none() ==> (*final(self)==*old(self) || final(self).mode() is Empty),
            !(responder_shape(raw.event()) && (old(self).mode() matches Command::Respond(ctx,_)
                && raw.event().address==query_driver::Address::Session((ctx as int+1) as u128,1))) ==> *final(self)==*old(self),
            out matches Some(v) ==> ({
                let offered=old(self).mode()->Respond_1;
                &&& v.valid() && v.event()==raw.event()
                &&& old(self).mode()==Command::Respond(v.id(),offered)
                &&& v.key()==offered.prepared().start().session().key
                &&& v.key()@==offered.prepared().encoded().subrange(4,36)
                &&& final(self).mode() matches Command::Responded(ctx,w) && ctx==v.id()
                    && w.address()==offered.address() && w.original()==offered.prepared()
                    && w.first()==v.first() && w.flight()==v.second()@
                    && owned::source_record::<S,K,H>(w.original(),w.worker(),w.first(),w.flight())
            }),
    {
        let Command::Respond(_,offered)=&self.state else{return None;};
        let key=offered.public_key();
        let (ctx,first,second)=self.peer(raw)?;
        Some(SecondReply{ctx,key,first,second,event:Ghost(raw.event())})
    }
}
}
