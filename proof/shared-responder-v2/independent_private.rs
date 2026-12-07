//! One independently scheduled original accepted row. No operation asks V2 whether the original may run.
use vstd::prelude::*;
use application_scheduler::{SecondReply,PrivateResponse,application_lane::Digest,
    flight_sessions::{TrafficOracle,first_read_pool::flight_stream::flight_history::PublicProjection},
    private_ports::{Registrar,Grant,ServicePort,ideal_port_events::{Account,Ledger,Phase,Event}}};
use ideal_port_boundary::{composition::Handler as IdealHandler,noise_nk::Primitives as Noise,source_transport_handoff::pool::Pool};
use owned_application::{Sessions,Checkpoint,PrivateResult,owned_records::Part,
    borrowed_ideal_receipt::{late_private_port::{self as late,Deferred,PromptSource},retry_private_port::LegacyStep}};
#[cfg(verus_keep_ghost)] use owned_application::borrowed_ideal_receipt::retry_private_port::quiet;
#[cfg(verus_keep_ghost)] use joint_port_delivery::{answer,completion_delta};
use confined_boundary::client;
use issued_outputs::RawPort;
use run_custody::ApplicationRoute;

verus! {
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub struct Address{pub attempt:usize,pub context:usize,pub wire:usize,pub request:usize,pub response:usize}
pub enum OriginalInput {Waiting,Stopped,Ready(Vec<u8>)}
pub struct Original<'b>{
    origin:Option<Address>,grant:Ghost<Option<Grant>>,account:Option<Box<Account<'b>>>,input:OriginalInput,records:Ghost<Seq<PrivateResponse>>,
}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum Choice {Waiting,Already,Declined,Accepted,Stopped}
impl<'b> Original<'b>{
    pub closed spec fn address(&self)->Option<Address>{self.origin}
    pub closed spec fn grant(&self)->Option<Grant>{self.grant@}
    pub closed spec fn account(&self)->Option<Account<'b>>{match self.account{Some(a)=>Some(*a),None=>None}}
    pub closed spec fn input(&self)->Option<Option<Seq<u8>>>{match self.input{OriginalInput::Waiting=>None,OriginalInput::Stopped=>Some(None),OriginalInput::Ready(v)=>Some(Some(v@))}}
    pub closed spec fn records(&self)->Seq<PrivateResponse>{self.records@}
    #[verifier::type_invariant]
    spec fn valid(&self)->bool{
        &&& self.address().is_some()==self.grant().is_some()
        &&& (self.address() matches Some(a) ==> {let g=self.grant().unwrap();g.seat()==a.wire && g.request_id()==late::zero()@ && g.address()==(a.attempt,a.context)})
        &&& (self.account() matches Some(a) ==> a.disciplined() && self.grant()==Some(a.grant()))
    }
    pub fn new()->(o:Self) ensures o.address().is_none() && o.grant().is_none() && o.account().is_none() && o.input().is_none() && o.records().len()==0,
    {Self{origin:None,grant:Ghost(None),account:None,input:OriginalInput::Waiting,records:Ghost(Seq::empty())}}
    pub fn connect<G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler>(&mut self,l:&mut Ledger<'b,G,P,D,X,A>,
        reg:&Registrar<'b>,pool:&mut Pool<X>,a:usize,c:usize,handler:A,request:usize,response:usize)->(r:(Choice,Option<(ServicePort<'b>,usize)>))
        where G::Reply:SecondReply,requires old(l).valid(),old(pool).valid(),handler.ready(),
        ensures final(l).valid(),final(pool).valid(),r.0==Choice::Already <==> old(self).address().is_some(),
            r.0==Choice::Accepted <==> r.1.is_some(),matches!(r.0,Choice::Already|Choice::Accepted|Choice::Declined),
            r.0!=Choice::Accepted ==> *final(self)==*old(self) && final(l).base().view()==old(l).base().view() && final(l).log()==old(l).log() && final(pool).rows()==old(pool).rows(),
            r.0==Choice::Already ==> *final(l)==*old(l) && *final(pool)==*old(pool),
            r.1 matches Some((srv,w)) ==> ({let g=srv.binding();let acc=final(self).account().unwrap();
                &&& final(self).address()==Some(Address{attempt:a,context:c,request,response,wire:w}) && final(self).account().is_some()
                &&& final(self).grant()==Some(g) && acc.grant()==g && acc.phase()==Phase::Connected && acc.disciplined() && acc.limit()==request
                &&& final(self).input()==old(self).input() && final(self).records()==old(self).records()
                &&& late::old_origin(*old(l),*final(l),*old(pool),*final(pool),g,a,c,request,w) && final(l).base().view().at(w).limit()==response
            }),
    {
        proof{use_type_invariant(&*self);}
        if self.origin.is_some(){return (Choice::Already,None);}
        let id=[0u8;8];assert(id==late::zero());
        let Some(handle)=l.connect(reg,pool,a,c,handler,id,request,response) else{return (Choice::Declined,None);};
        let service=handle.service;let w=handle.wire;
        let records=self.records;
        let mut input=OriginalInput::Waiting;std::mem::swap(&mut self.input,&mut input);
        *self=Self{origin:Some(Address{attempt:a,context:c,request,response,wire:w}),account:Some(Box::new(handle.client)),grant:Ghost(Some(service.binding())),input,records};
        (Choice::Accepted,Some((service,w)))
    }
    pub fn prompt<S:PromptSource>(&mut self,source:&mut S)->(r:Choice)
        ensures final(self).account()==old(self).account(),final(self).grant()==old(self).grant(),final(self).address()==old(self).address(),final(self).records()==old(self).records(),
            (r==Choice::Waiting)==old(self).address().is_none(),
            (r==Choice::Already)==(old(self).address().is_some() && old(self).input().is_some()),
            if r==Choice::Waiting || r==Choice::Already{*final(source)==*old(source) && *final(self)==*old(self)}else{
                final(self).input().is_some() && final(source).returns()==old(source).returns().push(final(self).input().unwrap()) &&
                (r==Choice::Accepted)==final(self).input().unwrap().is_some() && (r==Choice::Stopped)==final(self).input().unwrap().is_none()},
    {
        proof {use_type_invariant(&*self);}
        if self.origin.is_none(){return Choice::Waiting;}
        if !matches!(self.input,OriginalInput::Waiting){return Choice::Already;}
        match source.finish(){Some(body)=>{self.input=OriginalInput::Ready(body);Choice::Accepted},None=>{self.input=OriginalInput::Stopped;Choice::Stopped}}
    }
    pub fn submit<G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler>(&mut self,l:&mut Ledger<'b,G,P,D,X,A>)->(r:Choice)
        where G::Reply:SecondReply,requires old(l).valid(),ensures final(l).valid(),
            final(self).grant()==old(self).grant() && final(self).address()==old(self).address() && final(self).input()==old(self).input() && final(self).records()==old(self).records(),
            final(self).account().is_some()==old(self).account().is_some(),
            r!=Choice::Accepted ==> *final(self)==*old(self) && final(l).log()==old(l).log(),
            (r==Choice::Waiting)==(old(self).account().is_none() || old(self).input().is_none()),
            (r==Choice::Stopped)==(old(self).account().is_some() && old(self).input()==Some(None)),
            r==Choice::Accepted ==> ({let a=old(self).account().unwrap();let b=final(self).account().unwrap();let body=old(self).input().unwrap().unwrap();
                &&& a.phase()==Phase::Connected && b.phase()==Phase::Submitted && b.grant()==a.grant() && b.body()==body
                &&& final(l).log()==old(l).log().push(Event::Submit(a.grant(),body))}),
    {
        proof{use_type_invariant(&*self);}
        if self.account.is_none(){return Choice::Waiting;}
        let v=match &self.input{OriginalInput::Waiting=>return Choice::Waiting,OriginalInput::Stopped=>return Choice::Stopped,OriginalInput::Ready(v)=>v};
        let mut a=self.account.take().unwrap();let ok=a.submit(l,v.as_slice());self.account=Some(a);
        if ok{Choice::Accepted}else{Choice::Declined}
    }
    pub fn poll<G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler>(&mut self,l:&mut Ledger<'b,G,P,D,X,A>)->(out:(Option<PrivateResponse>,Ghost<LegacyStep>))
        where G::Reply:SecondReply,requires old(l).valid(),ensures final(l).valid(),out.0==out.1@.returned,
            final(self).grant()==old(self).grant() && final(self).address()==old(self).address() && final(self).input()==old(self).input() && final(self).account().is_some()==old(self).account().is_some(),
            out.1@.returned.is_some()==(old(self).account() matches Some(a) && a.phase()==Phase::Submitted && a.body().len()<=61440 && old(l).base().matches(a.grant()) && old(l).base().view().at(a.grant().seat()).released()),
            out.1@.called==old(self).account().is_some(),out.1@.authorized==completion_delta(old(l).log(),final(l).log()),
            out.1@.returned.is_none() ==> *final(self)==*old(self) && final(l).base().view()==old(l).base().view() && out.1@.observed.len()==0 && out.1@.authorized.len()==0,
            out.1@.returned matches Some(ret) ==> ({let g=old(self).grant().unwrap();let a=old(self).account().unwrap();
                &&& old(self).grant().is_some() && a.grant()==g && a.phase()==Phase::Submitted && old(l).base().matches(g)
                &&& old(l).base().view().at(g.seat()).released() && old(l).base().view().at(g.seat()).pending()==Some(ret)
                &&& final(self).records()==old(self).records().push(ret) && out.1@.observed==answer(g,ret.record@)
                &&& out.1@.phase==Some(final(self).account().unwrap().phase())
                &&& if out.1@.phase==Some(Phase::ValidatedOnly){out.1@.authorized.len()==0 && !old(l).qualified(g,a.body())}
                    else{out.1@.phase==Some(Phase::Completed) && out.1@.authorized==out.1@.observed && final(l).log().last().permitted()}
            }),
    {
        proof {use_type_invariant(&*self);}
        let Some(mut a)=self.account.take() else{return (None,Ghost(quiet()));};
        let response=joint_port_delivery::deliver(&mut a,l);let ghost returned=response;let g=Ghost(a.grant());let ghost phase=a.phase();
        let ghost observed=joint_port_delivery::returned(g@,response);let ghost authorized=completion_delta(old(l).log(),l.log());self.account=Some(a);
        proof{if let Some(p)=returned{self.records=Ghost(self.records@.push(p));}}
        (response,Ghost(LegacyStep{called:true,phase:Some(phase),returned,observed,authorized}))
    }
}
}
#[path="independent_private_rounds.rs"] pub mod rounds;
