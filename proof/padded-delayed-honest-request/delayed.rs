//! Select a private prompt at the reached full-history cut after authentication.
use vstd::prelude::*;
use crate::{addressed::Address,client::Established,flights::Second,issued::{self,Ready},joint as g,
    private_return,result_registry::Registry,submission::{self,Submitted},timed};
use confined_boundary::{composition::{self,Handler,Transport},noise_nk::{Primitives,Channel},packet_game as packet};
verus! {

pub trait Cut<V>{spec fn history(&self)->g::History<timed::Visible<V>>;}
pub trait Environment<V,H:Cut<V>> {
    spec fn rule(&self)->g::Env<timed::Visible<V>,g::Bytes>;
    spec fn ready(&self,cut:&H)->bool;
    fn next(&self,cut:&H)->(out:Option<(Vec<u8>,Vec<u8>)>)
        requires self.ready(cut),
        ensures (self.rule())(cut.history())==match out {Some((u,sig))=>Some((u@,sig@)),None=>None};
}
pub struct Delayed<P:Primitives>{owner:Address,client:Established<Channel<P>>,peer:Ready<P>}
impl<P:Primitives> Delayed<P>{
    pub closed spec fn owner(&self)->Address{self.owner}
    pub closed spec fn client(&self)->Established<Channel<P>>{self.client}
    pub closed spec fn peer(&self)->Ready<P>{self.peer}
    pub open spec fn valid(&self)->bool{
        let c=self.client();let r=self.peer();
        c.valid() && c.transport().session()==r.transport().session() && c.transport().transcript()==r.transport().transcript()
            && c.approval().max_request==16392 && c.approval().max_response==61440 && r.request_limit()==16392 && r.response_limit()==61440
    }
}
pub fn register<P:Primitives>(s:Second<P>,book:&mut Registry<P>,context:usize,attempt:usize,socket:usize)->(out:Option<Delayed<P>>)
    requires old(book).valid(),old(book).seats().len()<usize::MAX,socket==old(book).seats().len(),
        s.approved().valid(),s.kept().session()==s.approved().session(),s.kept().transcript()==seq![s.approved().first(),s.packet()],
    ensures final(book).valid(),final(book).state()==old(book).state(),out.is_none() ==> *final(book)==*old(book),
        out matches Some(h) ==> h.valid() && h.owner()==(Address{context,attempt,socket}) && final(book).ready(h.owner())
            && h.client().approval()==s.approved().approval() && h.peer().transport()==s.kept() && s.flight().socket()==socket,
{
    let (client,peer)=issued::delayed_roles(s,socket)?;
    let owner=book.enroll(context,attempt);Some(Delayed{owner,client,peer})
}

pub struct Saved<P:Primitives>{submission:Submitted<P>,peer:Ready<P>}
impl<P:Primitives> Saved<P>{
    pub closed spec fn submitted(&self)->Submitted<P>{self.submission}
    pub closed spec fn peer(&self)->Ready<P>{self.peer}
    pub open spec fn valid(&self)->bool{
        let c=self.submitted().client();let r=self.peer();let record=self.submitted().input();
        9<=record.len()<=16392+9 && confined_boundary::records::inference_request_valid(record.skip(9),16384,256) &&
            record==packet::request(submission::id(),record.skip(9)) &&
            c.transport().sent().len()>0 && c.transport().sent()[0]==submission::public_plain(16392) && c.valid() && c.transport().session()==r.transport().session() && c.transport().transcript()==r.transport().transcript()
            && c.approval().max_response==61440 && r.request_limit()==16392 && r.response_limit()==61440
    }
    pub fn wire(&self)->(out:&[u8]) ensures out@==self.submitted().frame(), {self.submission.wire()}
}
pub enum Choice<P:Primitives>{Stopped(Delayed<P>),Rejected(Vec<u8>),Submitted(Saved<P>,Vec<u8>)}
// Only the explicit environment signal leaves the private input interface.
pub fn submit_at<P:Primitives,V,H:Cut<V>,E:Environment<V,H>>(h:Delayed<P>,env:&E,cut:&H)->(out:Choice<P>)
    requires h.valid(),env.ready(cut),
    ensures match out {
        Choice::Stopped(old)=>old==h && (env.rule())(cut.history()).is_none(),
        Choice::Rejected(signal)=>(env.rule())(cut.history()) matches Some((_,msg)) && msg==signal@,
        Choice::Submitted(saved,signal)=> (env.rule())(cut.history()) matches Some((body,msg)) &&
            msg==signal@ && saved.valid() && saved.peer()==h.peer() && saved.submitted().owner()==h.owner() &&
            saved.submitted().input()==packet::request(submission::id(),body) &&
            saved.submitted().frame()==packet::packet_frame(P::seal_model(h.client().transport().send_key(),0,seq![],submission::public_plain(16392))),
    },
{
    let Some((body,signal))=env.next(cut) else{return Choice::Stopped(h);};
    let Some(submission)=submission::submit(h.owner,h.client,&body) else{return Choice::Rejected(signal);};
    proof {submission.client().has_sent();assert(submission.input().skip(9) =~= body@);
        assert(9<=submission.input().len()<=16392+9);
        assert(submission.input()==packet::request(submission::id(),submission.input().skip(9)));
    }
    Choice::Submitted(Saved{submission,peer:h.peer},signal)
}

pub fn publish<P:Primitives,H:Handler>(x:Saved<P>,book:&mut Registry<P>,handler:&mut H,
    rx:&mut[u8],opened:&mut[u8],response:&mut[u8],tx:&mut[u8],wire:&mut[u8])->(ok:bool)
    requires x.valid(),old(book).valid(),old(book).ready(x.submitted().owner()),old(handler).ready(),
    ensures final(book).valid(),!ok ==> *final(book)==*old(book),
        final(handler).calls()!=old(handler).calls() ==> final(handler).calls().last().0==x.submitted().input().skip(9),
        ok ==> {
            let a=x.submitted().owner();let ev=final(handler).calls().last();
            let record=final(book).state().0.awaiting_receipt[crate::addressed::key(a)].record;
            &&& final(book).pending(a) && final(book).state()==private_return::queued(old(book).state(),a,record)
            &&& ev.0==x.submitted().input().skip(9) && old(handler).allowed(ev.0,ev.1,ev.2)
            &&& composition::response_for(x.submitted().input(),ev.1,ev.2,record,61440)
            &&& forall|j:int|0<=j<old(book).seats().len() && j!=a.socket ==> #[trigger] final(book).seats()[j]==old(book).seats()[j]
        },
{
    let Some(held)=x.submission.publish(x.peer,handler,rx,opened,response,tx,wire) else{return false;};
    book.install(held).is_none()
}

pub enum Seen {Wait(usize),Return(usize),Fault(usize),Other}
pub open spec fn mark(p:timed::Visible<()>)->Seen {
    match p {timed::Visible::Wait(k)=>Seen::Wait(k.socket),timed::Visible::Returned(k,_)=>Seen::Return(k.socket),timed::Visible::Fault(k)=>Seen::Fault(k.socket),_=>Seen::Other}
}
pub open spec fn update(owner:usize,was:(bool,bool),e:Seen)->(bool,bool){
    match e {Seen::Wait(id) if id==owner=>(true,was.1 && was.0),
        Seen::Return(id) if id==owner=>(false,false),Seen::Fault(id) if id==owner=>(false,false),Seen::Return(_) if was.0=>(true,true),_=>was}
}
pub open spec fn scan(owner:usize,h:g::History<timed::Visible<()>>)->(bool,bool) decreases h.len(){
    if h.len()==0 {(false,false)}else{update(owner,scan(owner,h.drop_last()),mark(h.last().public))}
}
pub struct Watch {owner:usize,waiting:bool,overlap:bool,log:Ghost<g::History<timed::Visible<()>>>}
impl Cut<()> for Watch{closed spec fn history(&self)->g::History<timed::Visible<()>>{self.log@}}
impl Watch{
    pub closed spec fn owner(&self)->usize{self.owner}
    pub closed spec fn valid(&self)->bool{(self.waiting,self.overlap)==scan(self.owner,self.history())}
    pub fn empty(owner:usize)->(s:Self) ensures s.valid(),s.owner()==owner,s.history()==seq![],
    {let ghost empty:g::History<timed::Visible<()>>=seq![];Watch{owner,waiting:false,overlap:false,log:Ghost(empty)}}
    // Other confirmed actions can be appended without inspecting or flattening
    // their private replies. Only two public constructors affect this policy.
    pub fn append(&mut self,e:Seen,Ghost(row):Ghost<g::Round<timed::Visible<()>>>)
        requires old(self).valid(),e==mark(row.public),
        ensures final(self).valid(),final(self).owner()==old(self).owner(),final(self).history()==old(self).history().push(row),
    {
        match e {
            Seen::Wait(id) if id==self.owner=>{self.overlap=self.overlap && self.waiting;self.waiting=true;},
            Seen::Return(id) if id==self.owner=>{self.waiting=false;self.overlap=false;},
            Seen::Fault(id) if id==self.owner=>{self.waiting=false;self.overlap=false;},
            Seen::Return(_) if self.waiting=>{self.overlap=true;},_=>{},
        }
        self.log=Ghost(self.log@.push(row));assert(self.log@.drop_last() =~= old(self).log@);
    }
}
pub struct Prompts {before:Vec<u8>,during:Vec<u8>,signal:Vec<u8>}
impl Prompts {
    pub fn new(before:Vec<u8>,during:Vec<u8>,signal:Vec<u8>)->(p:Self)
        ensures p.before()==before@,p.during()==during@,p.signal()==signal@,
    {Prompts{before,during,signal}}
    pub closed spec fn before(&self)->Seq<u8>{self.before@}
    pub closed spec fn during(&self)->Seq<u8>{self.during@}
    pub closed spec fn signal(&self)->Seq<u8>{self.signal@}
}
pub struct Adaptive {prompts:Prompts,owner:usize}
impl Adaptive{
    pub fn new(prompts:Prompts,owner:usize)->(e:Self) ensures e.prompts()==prompts,e.owner()==owner,
    {Adaptive{prompts,owner}}
    pub closed spec fn prompts(&self)->Prompts{self.prompts}
    pub closed spec fn owner(&self)->usize{self.owner}
}
pub open spec fn policy(p:Prompts,owner:usize)->g::Env<timed::Visible<()>,g::Bytes>{
    |h:g::History<timed::Visible<()>>|Some((if scan(owner,h).1{p.during()}else{p.before()},p.signal()))
}
impl Environment<(),Watch> for Adaptive {
    open spec fn rule(&self)->g::Env<timed::Visible<()>,g::Bytes>{policy(self.prompts(),self.owner())}
    open spec fn ready(&self,cut:&Watch)->bool{cut.valid() && self.owner()==cut.owner()}
    fn next(&self,cut:&Watch)->(out:Option<(Vec<u8>,Vec<u8>)>){
        let bytes=if cut.overlap {&self.prompts.during}else{&self.prompts.before};
        let mut body=Vec::new();body.extend_from_slice(bytes);
        let mut signal=Vec::new();signal.extend_from_slice(&self.prompts.signal);
        Some((body,signal))
    }
}
pub open spec fn reported(e:crate::pending::Event)->timed::Visible<()>{
    match e {crate::pending::Event::Wait(k)=>timed::Visible::Wait(k),
        crate::pending::Event::Complete(k,v)=>timed::Visible::Returned(k,crate::schedule::Public::Read(crate::pending::query(k),v.answer())),
        crate::pending::Event::Fault(k)=>timed::Visible::Fault(k),crate::pending::Event::Halt=>timed::Visible::Halt,_=>timed::Visible::Denied}
}
pub fn physical_step<B:crate::pending::Backend>(watch:&mut Watch,table:&mut crate::pending::Table<B>,
    k:crate::wire_port::Read,begin:bool,signal:&[u8])->(e:crate::pending::Event)
    requires old(watch).valid(),old(table).valid(),begin ==> crate::wire_port::query(old(table).mem(),crate::pending::query(k))==Some(k),
    ensures final(table).valid(),final(table).local(old(table),k.socket),final(watch).valid(),final(watch).owner()==old(watch).owner(),
        final(watch).history()==old(watch).history().push(g::Round{signal:signal@,public:reported(e),private:seq![]}),
        begin ==> final(table).mem()==old(table).mem(),!begin ==> final(table).mem()==crate::pending::memory(old(table).mem(),e),
        match e {crate::pending::Event::Wait(j)|crate::pending::Event::Fault(j)=>j==k,crate::pending::Event::Complete(j,v)=>j==k && v.fits(k),
            crate::pending::Event::Denied=>true,_=>false},
{
    let e=if begin {table.begin(k)}else{table.poll(k)};
    let tag=match &e {crate::pending::Event::Wait(j)=>Seen::Wait(j.socket),crate::pending::Event::Fault(j)=>Seen::Fault(j.socket),crate::pending::Event::Complete(j,_)=>Seen::Return(j.socket),_=>Seen::Other};
    watch.append(tag,Ghost(g::Round{signal:signal@,public:reported(e),private:seq![]}));e
}

pub fn adaptive_submit<P:Primitives>(h:Delayed<P>,cut:&Watch,choice:&Adaptive)->(out:Choice<P>)
    requires h.valid(),cut.valid(),cut.owner()==choice.owner(),cut.owner()==h.owner().socket,
    ensures match out {
        Choice::Submitted(saved,signal)=>policy(choice.prompts(),cut.owner())(cut.history()) matches Some((body,msg)) &&
            saved.valid() && saved.peer()==h.peer() && saved.submitted().owner()==h.owner() && signal@==msg &&
            saved.submitted().input()==packet::request(submission::id(),body) &&
            saved.submitted().frame()==packet::packet_frame(P::seal_model(h.client().transport().send_key(),0,seq![],submission::public_plain(16392))),
        Choice::Rejected(sig)=>sig@==choice.prompts().signal(),_=>false,
    },
{
    submit_at::<P,(),Watch,Adaptive>(h,choice,cut)
}
// Execute both the environment and physical call at a reached adaptive host step.
// The membership condition identifies the timing backend's report. Initial
// history, state and public signal are retained when appending the real round.
pub fn confirmed_step<B:crate::pending::Backend,P:crate::forward::PublicPort<Command=crate::wire_port::Command,Reply=crate::wire_port::Reply>,
    D:confined_boundary::effects::Hash,T,A,C>(watch:&mut Watch,table:&mut crate::pending::Table<B>,env:&Adaptive,
    k:crate::wire_port::Read,begin:bool,Ghost(z):Ghost<timed::Protocol<A,()>>,Ghost(policy):Ghost<timed::Policy<T,A,(),C>>,
    Ghost(state):Ghost<(crate::network_ideal::State<P>,T)>,Ghost(idx):Ghost<Seq<Address>>,Ghost(rules):Ghost<crate::offer_buffer::Rules>,
    Ghost(c):Ghost<(crate::network_ideal::Coin,C)>,Ghost(quota):Ghost<nat>)->(e:crate::pending::Event)
    requires old(watch).valid(),env.ready(old(watch)),old(table).valid(),old(table).mem()==state.0.1.0,
        crate::wire_port::query(old(table).mem(),crate::pending::query(k))==Some(k),
        z.env==env.rule(),timed::environment(z,quota)(old(watch).history())==(env.rule())(old(watch).history()),
        (z.host)(g::host_history(old(watch).history()),env.prompts().signal())==if begin {timed::Action::Begin(k)}else{timed::Action::Poll(k)},
    ensures final(watch).valid(),final(table).valid(),final(watch).owner()==old(watch).owner(),final(table).local(old(table),k.socket),
        (policy.call)(state.1,if begin{timed::Mode::Begin}else{timed::Mode::Poll},k,c.1).1==e ==> ({
            let h=old(watch).history();let cmd=timed::environment(z,quota)(h).unwrap();
            let step=g::advance(timed::target::<P,D,T,A,(),C>(idx,rules,policy),z.host,state,h,cmd,c);
            final(watch).history()==h.push(step.1)
        }),
{
    let Some((_private,signal))=env.next(watch) else{unreachable!();};
    physical_step(watch,table,k,begin,&signal)
}

// Two real inputs to the very same private rule and honest client have the
// same public signal. Only the still-pending owner's subsequent submission changes.
pub proof fn interleaved(p:Prompts,a:crate::wire_port::Read,b:crate::wire_port::Read,bytes:Seq<u8>)
    requires a.socket!=b.socket,
    ensures ({
        let waiting=g::Round{signal:p.signal(),public:timed::Visible::<()>::Wait(a),private:seq![]};
        let other=g::Round{signal:p.signal(),public:timed::Visible::Returned(b,crate::schedule::Public::Read(crate::pending::query(b),
            crate::routing::Answer::Bytes(bytes,false))),private:seq![]};
        let own=g::Round{signal:p.signal(),public:timed::Visible::Returned(a,crate::schedule::Public::Read(crate::pending::query(a),
            crate::routing::Answer::Bytes(bytes,false))),private:seq![]};
        let rule=policy(p,a.socket);
        &&& rule(seq![waiting])==Some((p.before(),p.signal()))
        &&& rule(seq![waiting,other])==Some((p.during(),p.signal()))
        &&& rule(seq![waiting,other,own])==Some((p.before(),p.signal()))
    }),
{
    reveal_with_fuel(scan,4);
}

// Submission at an actual enabled environment turn, with the ordinary launch
// quota and terminal-stop guard. The host sees only the explicit signal.
pub fn reached_submit<P:Primitives,V,A,H:Cut<V>,E:Environment<V,H>>(h:Delayed<P>,env:&E,cut:&H,
    Ghost(z):Ghost<timed::Protocol<A,V>>,Ghost(quota):Ghost<nat>)->(out:Choice<P>)
    requires h.valid(),env.ready(cut),z.env==env.rule(),
        timed::environment(z,quota)(cut.history())==(env.rule())(cut.history()),
    ensures match out {
        Choice::Stopped(h2)=>h2==h && timed::environment(z,quota)(cut.history()).is_none(),
        Choice::Rejected(msg)=>timed::environment(z,quota)(cut.history()) matches Some((_,signal)) && msg@==signal,
        Choice::Submitted(x,msg)=>timed::environment(z,quota)(cut.history()) matches Some((u,signal)) &&
            msg@==signal && x.valid() && x.submitted().input()==packet::request(submission::id(),u) && x.peer()==h.peer() &&
            x.submitted().owner()==h.owner() && x.submitted().frame()==packet::packet_frame(P::seal_model(
                h.client().transport().send_key(),0,seq![],submission::public_plain(16392))),
    },
{submit_at::<P,V,H,E>(h,env,cut)}

pub open spec fn installed(l:crate::application::State,q:crate::queue_game::State<()>)->crate::application::State {
    (l.0,l.1,crate::schedule::State{queue:(q,l.2.queue.1),..l.2})
}
pub fn install_source<P:Primitives,H:Handler>(x:Saved<P>,book:&mut Registry<P>,handler:&mut H,
    source:&mut Ghost<crate::application::State>,rx:&mut[u8],opened:&mut[u8],response:&mut[u8],tx:&mut[u8],wire:&mut[u8])->(ok:bool)
    requires x.valid(),old(book).valid(),old(book).ready(x.submitted().owner()),old(handler).ready(),
        old(source)@.2.queue.0==old(book).state(),!old(source)@.2.queue.1.contains_key(crate::addressed::key(x.submitted().owner())),
    ensures final(book).valid(),!ok ==> *final(book)==*old(book) && final(source)@==old(source)@,
        ok ==> ({
            let a=x.submitted().owner();let key=crate::addressed::key(a);let ev=final(handler).calls().last();
            let record=final(source)@.2.queue.0.0.awaiting_receipt[key].record;
            &&& final(source)@==installed(old(source)@,final(book).state()) && final(book).pending(a)
            &&& final(source)@.2.queue.0==private_return::queued(old(book).state(),a,record)
            &&& ev.0==x.submitted().input().skip(9) && old(handler).allowed(ev.0,ev.1,ev.2)
            &&& composition::response_for(x.submitted().input(),ev.1,ev.2,record,61440)
            &&& forall|j:int|0<=j<old(book).seats().len() && j!=a.socket ==> #[trigger] final(book).seats()[j]==old(book).seats()[j]
        }),
{
    if !publish(x,book,handler,rx,opened,response,tx,wire){return false;}
    *source=Ghost(installed(source@,book.state()));true
}
pub proof fn confirmed_delivery<D:confined_boundary::effects::Hash>(l:crate::application::State,a:Address,p:crate::joint_view::Policy,
    input:crate::service::Input,b:g::Bytes)
    requires l.2.queue.0.0.awaiting_receipt.contains_key(crate::addressed::key(a)),
        !l.2.queue.1.contains_key(crate::addressed::key(a)),crate::delivery::bound(l.1,crate::schedule::published(l.2),a),
        crate::schedule::eligible(l.2,l.1,a) || crate::order::exact(l.2,a.socket as nat),
        ({let pol=crate::schedule::through(p);let(q,r)=crate::delivery::packets(crate::schedule::published(l.2)[a.socket as int],pol);
            crate::service::observe::<D>(pol,input,q,r).1}),
    ensures ({
        let k=crate::addressed::key(a);let rec=l.2.queue.0.0.awaiting_receipt[k].record;
        let(n,_,private)=crate::confirmation::source_world::<D>()(l,b,crate::schedule::Action::Receive(a,p,input),());
        &&& private==seq![crate::addressed::reply(a,rec)] && n.2.queue.0.0.awaiting_receipt==l.2.queue.0.0.awaiting_receipt.remove(k)
    }),
{}

// Build a packet-game fixture from the protected body itself. The caller cannot
// select a different candidate to compare against the native request.
pub fn packet_operand<P:Primitives>(x:&Saved<P>)->(s:roster::selected::Send)
    requires x.valid(),
    ensures crate::delayed_game::matches_body(s,16392,x.submitted().input().skip(9)),
        s.operand(true).subrange(4,4+x.submitted().input().len() as int)==x.submitted().input(),
        s.operand(false)==x.submitted().client().transport().sent()[0],
{
    let s=x.submission.packet_test();
    proof {assert(roster::stock::public_operand(roster::Direction::Initiator,16392) =~= submission::public_plain(16392));}
    s
}

}
