use super::*;
use confined_boundary::{composition,handshake::Session,policy,Completion};
verus! {
pub struct Observation<A:Handler> {
    input:Vec<u8>,output:Vec<u8>,completion:Completion, source:Ghost<A>,
}
pub struct CheckedHandler<A:Handler> { actual:A, last:Option<Observation<A>> }
impl<A:Handler> Observation<A> {
    pub closed spec fn source(&self)->A{self.source@}
    pub closed spec fn input(&self)->Seq<u8>{self.input@}
    pub closed spec fn output(&self)->Seq<u8>{self.output@}
    pub closed spec fn completion(&self)->Completion{self.completion}
    pub open spec fn valid(&self)->bool{self.source().allowed(self.input(),self.output(),self.completion())}

    // Compare only with the private input, output and status actually obtained
    // at Handler::invoke. No API receives a proposed completion or output.
    fn selected(&self,body:&[u8],record:&[u8])->(ok:bool)
        ensures ok==(record.len()>=10 && self.input()==body@ &&
            composition::selected(self.completion(),self.output(),record@[9],record@.skip(10))),
    {
        if record.len()<10 || !policy::same_bytes(&self.input,body){return false;}
        let (code,n)=match self.completion {
            Completion::Complete(n) if n<=self.output.len()=>(0u8,n),Completion::Complete(_)=>(3,0),
            Completion::Rejected=>(1,0),Completion::Cancelled=>(2,0),Completion::Failed=>(3,0),
        };
        let ok=record[9]==code && policy::same_bytes(&self.output[..n],&record[10..]);
        assert(self.output@.take(0) =~= Seq::<u8>::empty());
        ok
    }
}
impl<A:Handler> Handler for CheckedHandler<A> {
    closed spec fn ready(&self)->bool {self.actual.ready() && (self.last matches Some(w) ==> w.valid())}
    closed spec fn calls(&self)->Seq<(Seq<u8>,Seq<u8>,Completion)>{self.actual.calls()}
    closed spec fn allowed(&self,q:Seq<u8>,o:Seq<u8>,c:Completion)->bool {self.actual.allowed(q,o,c)}
    fn invoke(&mut self,request:&[u8],output:&mut[u8])->(c:Completion) {
        let source=Ghost(self.actual);
        let c=self.actual.invoke(request,output);
        assert(source@==old(self).actual);
        assert(source@.allowed(request@,output@,c));
        let mut input=Vec::new();input.extend_from_slice(request);
        let mut produced=Vec::new();produced.extend_from_slice(output);
        let completion=match &c {Completion::Complete(n)=>Completion::Complete(*n),Completion::Failed=>Completion::Failed,
            Completion::Cancelled=>Completion::Cancelled,Completion::Rejected=>Completion::Rejected};
        assert(input@ =~= request@);
        assert(produced@ =~= output@);
        assert(completion==c);
        assert(source@.allowed(input@,produced@,completion));
        let w=Observation{input,output:produced,completion,source};
        assert(w.valid());self.last=Some(w);
        c
    }
}
pub enum Event<A:Handler>{
    Connect(Grant,Session,Seq<Seq<u8>>), Submit(Grant,Seq<u8>),
    Complete(Grant,Seq<u8>,Seq<u8>,A,Seq<u8>,Completion,usize),
}
impl<A:Handler> Event<A> {
    pub open spec fn grant(&self)->Grant{
        match self {Self::Connect(g,_,_)|Self::Submit(g,_)|Self::Complete(g,_,_,_,_,_,_)=>*g}
    }
    pub open spec fn permitted(&self)->bool {
        match self {
            Self::Complete(g,body,record,source,output,c,limit)=>{
                let q=seq![1u8]+g.request_id()+*body;
                &&& records::request_valid(q,61440) && q.skip(9)==*body
                &&& source.allowed(*body,*output,*c)
                &&& composition::response_for(q,*output,*c,*record,*limit)
            }, _=>true,
        }
    }
}
pub enum Delivered { Qualified(PrivateResponse), Unmatched(PrivateResponse) }
impl Delivered {
    pub open spec fn returned(&self)->PrivateResponse {match self {Self::Qualified(p)|Self::Unmatched(p)=>*p}}
}
pub open spec fn sound_log<A:Handler>(events:Seq<Event<A>>)->bool {
    forall|i:int| 0<=i<events.len() ==> #[trigger] events[i].permitted()
}
proof fn append_sound<A:Handler>(prior:Seq<Event<A>>,event:Event<A>)
    requires sound_log(prior),event.permitted(),
    ensures sound_log(prior.push(event)),
{
    assert forall|i:int| 0<=i<prior.push(event).len() implies #[trigger] prior.push(event)[i].permitted() by {
        if i<prior.len(){assert(prior[i].permitted());}
    }
}
#[derive(Copy,Clone,PartialEq,Eq,Debug)]
pub enum Phase {Connected,Submitted,ValidatedOnly,Completed}
enum Local {Connected,Submitted(Vec<u8>),ValidatedOnly,Completed}
#[derive(PartialEq,Eq)]
pub enum Kind {Connect,Submit,Complete}
pub struct Account<'brand>{port:ClientPort<'brand>,state:Local,limit:usize,history:Ghost<Seq<Kind>>}
pub struct Connection<'brand>{pub client:Account<'brand>,pub service:ServicePort<'brand>,pub wire:usize}
pub struct Ledger<'brand,G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>{
    inner:Hub<'brand,G,P,H,X,CheckedHandler<A>>, events:Ghost<Seq<Event<A>>>,
}
impl<'brand,G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>
Ledger<'brand,G,P,H,X,A> where G::Reply:SecondReply {
    pub closed spec fn base(&self)->Hub<'brand,G,P,H,X,CheckedHandler<A>> {self.inner}
    pub closed spec fn log(&self)->Seq<Event<A>>{self.events@}
    pub open spec fn valid(&self)->bool {
        self.base().view().valid() && sound_log(self.log())
    }
    pub fn bind(factory:Factory<'brand>,s:Scheduler<G,P,H>)->(v:(Self,Registrar<'brand>))
        requires s.valid(),ensures v.0.valid(),v.0.log().len()==0,v.0.base().view().machine()==s,
    {
        let (inner,r)=factory.bind(s);(Self{inner,events:Ghost(Seq::empty())},r)
    }
    pub fn connect(&mut self,r:&Registrar<'brand>,pool:&mut ResidentPool<X>,a:usize,c:usize,handler:A,id:[u8;8],mr:usize,ms:usize)
        ->(result:Option<Connection<'brand>>)
        requires old(self).valid(),old(pool).valid(),handler.ready(),
        ensures final(self).valid(),final(pool).valid(),match result {
            None=>final(self).log()==old(self).log() && final(self).base().view()==old(self).base().view() && final(pool).rows()==old(pool).rows(),
            Some(v)=>{
                let g=v.client.grant();let p=final(self).base().view().at(g.seat());let s=old(self).base().view().machine();
                &&& v.client.limit()==mr && p.request_limit()==mr
                &&& v.client.disciplined() && v.client.history()==seq![Kind::Connect] && v.client.phase()==Phase::Connected && v.service.binding()==g && v.wire==g.seat()
                &&& g.address()==(a,c) && g.request_id()==id@ && final(self).base().matches(g)
                &&& s.joins(a,c,p.receiver().transcript()) && s.protected_context(a)==c
                &&& final(pool).rows()==old(pool).rows().update(a as int,Resident::Closed)
                &&& final(self).log()==old(self).log().push(Event::Connect(g,p.receiver().session(),p.receiver().transcript()))
            }
        },
    {
        let issued=r.admit(&mut self.inner,pool,a,c,CheckedHandler{actual:handler,last:None},id,mr,ms)?;
        let ghost g=issued.client.binding();let ghost t=self.base().view().at(g.seat()).receiver();
        proof {let ev=Event::Connect(g,t.session(),t.transcript());append_sound(self.events@,ev);self.events=Ghost(self.events@.push(ev));}
        let ghost history=seq![Kind::Connect];
        Some(Connection{client:Account{port:issued.client,state:Local::Connected,limit:mr,history:Ghost(history)},service:issued.service,wire:issued.wire})
    }
    pub fn serve(&mut self,s:&ServicePort<'brand>,mode:ReleaseMode)
        requires old(self).valid(),ensures final(self).valid(),final(self).log()==old(self).log(),
            if old(self).base().matches(s.binding()) {framed(old(self).base().view(),final(self).base().view(),s.binding())}
            else {final(self).base().view()==old(self).base().view()},
    {s.serve(&mut self.inner,mode);}
    pub fn public(&mut self,wire:usize)->(r:WireAccess<'_,G,P,H,X,CheckedHandler<A>>)
        ensures r.view()==old(self).base().view(),r.index()==wire,final(self).base().view()==r.returned(),final(self).log()==old(self).log(),
    {self.inner.public(wire)}
    fn position(&self,grant:&Grant)->(r:Option<Position>)
        requires self.valid(),ensures r==if self.base().matches(*grant) {Some(self.base().view().at(grant.seat()).position(Side::Client))} else {None},
    {
        if !self.inner.accepts(grant){return None;}
        let k=grant.slot;
        assert(SharedConversations::fits(self.base().view().entries()[k as int],self.base().view().machine()));
        Some(self.inner.store.scheduler.as_ref().unwrap().status(Side::Client,grant.attempt))
    }
}
impl<'brand> Account<'brand> {
    pub closed spec fn limit(&self)->usize{self.limit}
    pub closed spec fn history(&self)->Seq<Kind>{self.history@}
    pub open spec fn disciplined(&self)->bool {
        self.history()==match self.phase(){
            Phase::Connected=>seq![Kind::Connect],
            Phase::Submitted|Phase::ValidatedOnly=>seq![Kind::Connect,Kind::Submit],
            Phase::Completed=>seq![Kind::Connect,Kind::Submit,Kind::Complete],
        }
    }
    pub closed spec fn grant(&self)->Grant{self.port.binding()}
    pub closed spec fn phase(&self)->Phase {match self.state{Local::Connected=>Phase::Connected,Local::Submitted(_)=>Phase::Submitted,
        Local::ValidatedOnly=>Phase::ValidatedOnly,Local::Completed=>Phase::Completed}}
    pub closed spec fn body(&self)->Seq<u8>{match self.state{Local::Submitted(v)=>v@,_=>Seq::empty()}}
    pub fn submit<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
        &mut self,ledger:&mut Ledger<'brand,G,P,H,X,A>,body:&[u8])->(accepted:bool)
        where G::Reply:SecondReply,
        requires old(ledger).valid(),old(self).disciplined(),
        ensures final(ledger).valid(),final(self).disciplined(),final(self).grant()==old(self).grant(),final(self).limit()==old(self).limit(),
            old(self).phase()!=Phase::Connected || body.len()>old(self).limit() || body.len()>61440 ==>
                !accepted && *final(ledger)==*old(ledger),
            if accepted {
                let g=old(self).grant();let before=old(ledger).base().view();let after=final(ledger).base().view();
                let call=after.machine().applications().last();
                &&& final(self).history()==old(self).history().push(Kind::Submit)
                &&& old(self).phase()==Phase::Connected && final(self).phase()==Phase::Submitted && final(self).body()==body@
                &&& final(ledger).log()==old(ledger).log().push(Event::Submit(g,body@))
                &&& framed(before,after,g) && before.at(g.seat()).position(Side::Client)==Position::Application(Stage::RequestInput)
                &&& after.at(g.seat()).position(Side::Client)==Position::Application(Stage::Writing(application_frame::Phase::Request))
                &&& after.machine().applications()==before.machine().applications().push(call)
                &&& call.0.channel==Input::InitiatorSend && call.0.session==g.address().0
                &&& call.1 matches In::Request(q,false) && q@==seq![1u8]+g.request_id()+body@
            } else {*final(self)==*old(self) && final(ledger).log()==old(ledger).log()},
    {
        if !matches!(self.state,Local::Connected) || body.len()>self.limit || body.len()>61440 {return false;}
        if !matches!(ledger.position(&self.port.grant),Some(Position::Application(Stage::RequestInput))){return false;}
        let result=self.port.submit(&mut ledger.inner,body);
        if !matches!(result,Outcome::Applied(true)) || !matches!(ledger.position(&self.port.grant),
                Some(Position::Application(Stage::Writing(application_frame::Phase::Request)))) {return false;}
        let mut copy=Vec::new();copy.extend_from_slice(body);
        self.state=Local::Submitted(copy);
        proof { self.history=Ghost(self.history@.push(Kind::Submit));assert(self.history@ =~= seq![Kind::Connect,Kind::Submit]); }
        proof{let e=Event::Submit(self.grant(),body@);append_sound(ledger.events@,e);ledger.events=Ghost(ledger.events@.push(e));}
        true
    }
}
}
