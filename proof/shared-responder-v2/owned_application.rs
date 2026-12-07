//! One protected dispatcher for honest requests, responses and private completion.
pub mod owned_records;
pub mod selected_producer;
use client_stream::{Endpoint,Sockets};
use confined_boundary::{client,composition::Handler,policy,records};
use issued_outputs::RawPort;
use owned_records::{Buffers,Part,Produced,Write};
use query_driver::{Call,Input};
use run_custody::ApplicationRoute;
use std::rc::Rc;
use vstd::prelude::*;
use wire_origin::{Answer,Log,Owner,Payload};

verus! {
/// A concrete handler may restrict admission to its immutable checkpoint.
pub trait Checkpoint:Handler {const MODEL:Option<[u8;32]>;}
pub struct Order {
    ep:Endpoint,socket:usize,home:Ghost<nat>,id:[u8;8],request:Vec<u8>,cipher:Rc<Vec<u8>>,cut:Ghost<Log>,finish:Ghost<int>,first:Ghost<int>,approval:Ghost<client::Approval>,
}
impl Order {
    pub closed spec fn socket(&self)->usize{self.socket}
    pub closed spec fn home(&self)->nat{self.home@}
    pub closed spec fn ep(&self)->Endpoint {self.ep}
    pub closed spec fn id(&self)->[u8;8]{self.id}
    pub closed spec fn request(&self)->Seq<u8>{self.request@}
    pub closed spec fn ciphertext(&self)->Seq<u8>{self.cipher@}
    pub closed spec fn cut(&self)->Log{self.cut@}
    pub closed spec fn first(&self)->int{self.first@}
    pub closed spec fn approval(&self)->client::Approval{self.approval@}
    pub closed spec fn finish(&self)->int{self.finish@}
    pub open spec fn valid(&self)->bool {
        let e=self.ep();let l=self.cut();
        &&& 0<e.request<=61440 && 0<e.response<=61440
        &&& records::request_valid(self.request(),e.request as usize) && self.request().subrange(1,9)==self.id()@
        &&& self.ciphertext().len()==self.request().len()+16
        &&& e.model==self.approval().deployment@[1]
        &&& (e.request,e.response)==(self.approval().max_request,self.approval().max_response)
        &&& 0<=self.first()<self.finish()<l.len()-1
        &&& l[self.first()].0==Call{channel:Input::InitiatorFirst,context:e.context,session:e.attempt}
        &&& l[self.first()].1 is First && l[self.first()].2 is First
        &&& l[self.finish()].0==Call{channel:Input::InitiatorFinish,context:e.context,session:e.attempt}
        &&& l[self.finish()].1==Payload::Finish(e.second) && l[self.finish()].2==Answer::Finished
        &&& l.last().0==Call{channel:Input::InitiatorSend,context:e.context,session:e.attempt}
        &&& (l.last().1 matches Payload::Request(v,false) && v@==self.request())
        &&& (l.last().2 matches Answer::Cipher(c) && c@==self.ciphertext())
    }
}

pub struct Published<H:Checkpoint> {produced:Produced<H>,cipher:Rc<Vec<u8>>,cut:Ghost<Log>}
impl<H:Checkpoint> Published<H> {
    pub closed spec fn produced(&self)->Produced<H>{self.produced}
    pub closed spec fn ciphertext(&self)->Seq<u8>{self.cipher@}
    pub closed spec fn cut(&self)->Log{self.cut@}
    pub open spec fn valid(&self,o:Order,g:Log)->bool {
        let l=self.cut();
        &&& o.valid() && certified_grant(o,g) && g.is_prefix_of(l) && g.len()<l.len()
        &&& self.produced().valid(o.request(),o.ep().response) && self.ciphertext().len()==self.produced().bytes().len()+16
        &&& l.last().0==Call{channel:Input::ResponderSend,context:o.ep().context,session:0}
        &&& (l.last().1 matches Payload::Response(v,false) && v@==self.produced().bytes())
        &&& (l.last().2 matches Answer::Cipher(c) && c@==self.ciphertext())
    }
}
pub open spec fn certified_grant(o:Order,g:Log)->bool {
    &&& o.cut().is_prefix_of(g) && o.cut().len()<g.len()
    &&& wire_origin::grants_at(g,g.len()-1,o.ep().context,o.ep().attempt)
    &&& (g.last().1 matches Payload::Receive(v) && v@==o.ciphertext())
}
pub struct Acknowledged {digest:[u8;32],cut:Ghost<Log>}
impl Acknowledged {
    pub closed spec fn digest(&self)->[u8;32]{self.digest}
    pub closed spec fn cut(&self)->Log{self.cut@}
    pub open spec fn valid<C:client::Primitives,H:Checkpoint>(&self,o:Order,g:Log,r:Published<H>)->bool {
        let l=self.cut();
        &&& r.valid(o,g) && r.cut().is_prefix_of(l) && r.cut().len()<l.len()
        &&& l.last().0==Call{channel:Input::InitiatorReceive,context:o.ep().context,session:o.ep().attempt}
        &&& (l.last().1 matches Payload::Deliver(v) && v@==r.ciphertext())
        &&& (l.last().2 matches Answer::Receipt(d) && d@==self.digest()@)
        &&& self.digest()==C::digest(r.ciphertext())
    }
}

// The terminal value can only be constructed inside this module.
pub struct PrivateResult<H:Checkpoint> {
    order:Order, grant:Ghost<Log>, response:Published<H>, receipt:Acknowledged, flush:Write, request_flush:Write, second_flush:Ghost<Write>,
}
impl<H:Checkpoint> PrivateResult<H> {
    pub closed spec fn order(&self)->Order{self.order}
    pub closed spec fn response(&self)->Published<H>{self.response}
    pub closed spec fn receipt(&self)->Acknowledged{self.receipt}
    pub closed spec fn grant(&self)->Log{self.grant@}
    pub closed spec fn flush(&self)->Write{self.flush}
    pub closed spec fn second_flush(&self)->Write{self.second_flush@}
    pub closed spec fn request_flush(&self)->Write{self.request_flush}
    pub open spec fn valid<C:client::Primitives>(&self)->bool {
        &&& (H::MODEL matches Some(digest) ==> self.order().ep().model==digest)
        &&& self.receipt().valid::<C,H>(self.order(),self.grant(),self.response())
        &&& self.second_flush().valid() && self.second_flush().part()==Part::Done
        &&& self.second_flush().wire()==confined_boundary::effects::frame(self.order().ep().second@)
        &&& self.request_flush().valid() && self.request_flush().part()==Part::Done
        &&& self.request_flush().wire()==confined_boundary::effects::frame(self.order().ciphertext())
        &&& self.flush().valid() && self.flush().part()==Part::Done
        &&& self.flush().wire()==confined_boundary::effects::frame(self.receipt().digest()@)
    }
    pub fn record(&self)->(value:&[u8]) ensures value@==self.response().produced().bytes(),{self.response.produced.bytes_ref()}
}
pub struct Submission {pub id:[u8;8],pub body:Vec<u8>,pub buffers:Buffers}
// This is a private application port installed when its socket is opened.
// The public network steps can schedule it but never select a new destination.
pub trait PrivatePort<H:Checkpoint> {
    spec fn address(&self)->nat;
    spec fn submitted(&self)->Seq<([u8;8],Seq<u8>)>;
    spec fn delivered(&self)->Seq<Seq<u8>>;
    fn read(&mut self)->(out:Option<Submission>)
        ensures final(self).address()==old(self).address(),final(self).delivered()==old(self).delivered(),
            final(self).submitted()==match out {Some(s)=>old(self).submitted().push((s.id,s.body@)),None=>old(self).submitted()},
    ;
    fn complete(&mut self,value:PrivateResult<H>)
        ensures final(self).address()==old(self).address(),final(self).submitted()==old(self).submitted(),
            final(self).delivered()==old(self).delivered().push(value.response().produced().bytes()),
    ;
}

pub struct Work<H:Checkpoint> {
    order:Order, request_write:Write, grant:Option<Ghost<Log>>, response:Option<Published<H>>, response_write:Option<Write>,
    ack:Option<Acknowledged>,receipt_write:Option<Write>,second_flush:Ghost<Option<Write>>,tried:bool,answered:bool,
}
impl<H:Checkpoint> Work<H> {
    pub closed spec fn order(&self)->Order{self.order}
    pub closed spec fn request_write(&self)->Write{self.request_write}
    pub closed spec fn second_flush(&self)->Option<Write>{self.second_flush@}
    pub closed spec fn grant(&self)->Option<Log>{match self.grant{Some(g)=>Some(g@),None=>None}}
    pub closed spec fn response(&self)->Option<Published<H>>{self.response}
    pub closed spec fn response_write(&self)->Option<Write>{self.response_write}
    pub closed spec fn ack(&self)->Option<Acknowledged>{self.ack}
    pub closed spec fn receipt_write(&self)->Option<Write>{self.receipt_write}
    pub closed spec fn attempted_response(&self)->bool{self.answered}
    pub closed spec fn attempted_open(&self)->bool{self.tried}
    pub open spec fn cut(&self)->Log {
        if let Some(a)=self.ack(){a.cut()}else if let Some(r)=self.response(){r.cut()}
        else if let Some(g)=self.grant(){g}else{self.order().cut()}
    }
    pub open spec fn valid<C:client::Primitives>(&self)->bool {
        let o=self.order();
        &&& (H::MODEL matches Some(digest) ==> o.ep().model==digest)
        &&& o.valid() && self.request_write().valid() && self.request_write().wire()==confined_boundary::effects::frame(o.ciphertext())
        &&& self.grant().is_some()==self.second_flush().is_some()
        &&& (self.second_flush() matches Some(s) ==> s.valid() && s.part()==Part::Done
            && s.wire()==confined_boundary::effects::frame(o.ep().second@))
        &&& (self.grant() matches Some(g) ==> certified_grant(o,g))
        &&& (self.response().is_some() ==> self.attempted_response())
        &&& (self.ack().is_some() ==> self.attempted_open())
        &&& self.response().is_some()==self.response_write().is_some()
        &&& (self.response() matches Some(r) ==> {
            let w=self.response_write().unwrap();
            &&& self.grant().is_some() && r.valid(o,self.grant().unwrap()) && w.valid() && w.wire()==confined_boundary::effects::frame(r.ciphertext())
        })
        &&& self.ack().is_some()==self.receipt_write().is_some()
        &&& (self.ack() matches Some(a) ==> {
            let w=self.receipt_write().unwrap();
            &&& self.response().is_some() && self.request_write().part()==Part::Done
            &&& a.valid::<C,H>(o,self.grant().unwrap(),self.response().unwrap())
            &&& w.valid() && w.wire()==confined_boundary::effects::frame(a.digest()@)
        })
    }
}
pub enum Account<H:Checkpoint> {Idle,Active(Work<H>),Ended(Option<Write>)}
pub struct Seat<P:PrivatePort<H>,H:Checkpoint> {
    port:P,account:Account<H>,home:Ghost<nat>,initial:Ghost<Seq<Seq<u8>>>,
}
impl<P:PrivatePort<H>,H:Checkpoint> Seat<P,H>{
    pub closed spec fn port(&self)->P {self.port}
    pub closed spec fn account(&self)->Account<H>{self.account}
    pub closed spec fn home(&self)->nat{self.home@}
    pub closed spec fn initial(&self)->Seq<Seq<u8>>{self.initial@}
    pub open spec fn writer(&self,output:Output)->Option<Write>{
        match self.account(){
            Account::Active(w)=>w.writer(output),
            Account::Ended(w) if output==Output::Response=>w,
            _=>None,
        }
    }
    pub open spec fn valid<C:client::Primitives>(&self,log:Log)->bool {
        &&& self.port().address()==self.home()
        &&& (self.account() matches Account::Ended(Some(w)) ==> w.valid())
        &&& (self.account() matches Account::Active(w) ==> {
            &&& w.valid::<C>() && w.cut().is_prefix_of(log) && w.order().home()==self.home()
            &&& self.port().submitted().len()>0 && self.port().submitted().last()==(w.order().id(),w.order().request().skip(9))
            &&& self.port().delivered()==self.initial()
        })
        &&& (self.account() is Idle ==> self.port().delivered()==self.initial())
    }
}
pub struct SentFlight {bytes:[u8;48],writer:Write}
pub struct Server {context:usize,maximum:u32,second:Option<SentFlight>,used:bool}
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum Output {Request,Response,Receipt}
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum Outcome { Waiting,Refused,Published,Granted,Silent,Disagreement }
pub struct Sessions<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>> {
    hub:Sockets<'p,C,G,R>,seats:Vec<Seat<P,H>>,servers:Vec<Server>,handler:H,
}
}

include!("application_steps.rs.in");
