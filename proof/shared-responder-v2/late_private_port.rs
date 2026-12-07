//! The private receiver is fixed before authentication; only later addressed calls can supply input.
use super::*;
use super::retry_private_port::{History,LegacyStep};
use crate::{Account as V2Account,Outcome,Sessions};
use confined_boundary::{client,policy};
#[cfg(verus_keep_ghost)] use ideal_port_boundary::composition::Transport;
#[cfg(verus_keep_ghost)] use ideal_port_boundary::source_transport_handoff::pool::Resident;
use issued_outputs::RawPort;
use run_custody::ApplicationRoute;
use client_stream::Endpoint;
use client_stream_io::Phase as SocketPhase;

verus! {
pub open spec fn old_origin<'b,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler>(
    before:Ledger<'b,G,P,D,X,A>,after:Ledger<'b,G,P,D,X,A>,pool:Pool<X>,rest:Pool<X>,g:Grant,
    a:usize,c:usize,rq:usize,wire:usize)->bool where G::Reply:SecondReply,
{
    let v=after.base().view().at(g.seat());let machine=before.base().view().machine();
    &&& wire==g.seat() && g.address()==(a,c) && after.base().matches(g) && v.request_limit()==rq
    &&& machine.joins(a,c,v.receiver().transcript()) && machine.protected_context(a)==c
    &&& a<pool.rows().len() && (pool.rows()[a as int] matches Resident::Application(pair)
        && pair.client()==v.receiver() && pair.server()==v.endpoint().crypto())
    &&& rest.rows()==pool.rows().update(a as int,Resident::Closed)
    &&& after.log()==before.log().push(Event::Connect(g,v.receiver().session(),v.receiver().transcript()))
}
pub open spec fn authenticated<'p,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,B:PrivatePort<H>>(
    app:Sessions<'p,C,N,R,H,B>,s:usize,e:Endpoint)->bool{
    let at=app.hub().slots()[s as int];let a=e.attempt;let d=app.hub().clients().approvals()[a as int];
    &&& s<app.seats().len() && at.view().phase==SocketPhase::Connected && at.binding().attempt==Some(a)
    &&& a<app.hub().clients().approvals().len() && d.valid::<C>() && e.context==d.source().context
    &&& e.model==d.accepted.deployment@[1] && (e.request,e.response)==(d.accepted.max_request,d.accepted.max_response)
    &&& e.second@==at.view().input
    &&& at.binding().finish_at.is_some() && app.log()[at.binding().finish_at.unwrap()].2==wire_origin::Answer::Finished
}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum InputState{Waiting,Ready,Oversize,Stopped}
enum Prompt {Ready(Vec<u8>,Buffers),Oversize(Vec<u8>),Stopped}
// An old grant is acquired once. Its protected values never enter the host packet API.
pub struct Deferred<'b>{
    home:usize,input:Option<Prompt>,read:bool,outputs:Vec<Vec<u8>>,
    accepted:Option<Box<Connected<'b>>>,history:Option<Box<History<'b>>>,bound:Option<Endpoint>,grant:Ghost<Option<Grant>>,
}
impl<'b> Deferred<'b>{
    pub closed spec fn socket(&self)->usize{self.home}
    pub closed spec fn grant(&self)->Option<Grant>{self.grant@}
    pub closed spec fn endpoint(&self)->Option<Endpoint>{self.bound}
    pub closed spec fn connected(&self)->Option<Connected<'b>>{match self.accepted{Some(p)=>Some(*p),None=>None}}
    pub closed spec fn history(&self)->Option<History<'b>>{match self.history{Some(p)=>Some(*p),None=>None}}
    pub closed spec fn state(&self)->InputState{match self.input {None=>InputState::Waiting,Some(Prompt::Stopped)=>InputState::Stopped,Some(Prompt::Oversize(_))=>InputState::Oversize,_=>InputState::Ready}}
    pub closed spec fn body(&self)->Option<Seq<u8>>{match self.input{Some(Prompt::Ready(b,_))|Some(Prompt::Oversize(b))=>Some(b@),_=>None}}
    pub closed spec fn read_once(&self)->bool{self.read}
    pub closed spec fn values(&self)->Seq<Seq<u8>>{self.outputs@.map(|_:int,b:Vec<u8>|b@)}
    pub open spec fn submissions(&self)->Seq<([u8;8],Seq<u8>)>{
        if self.read_once() && self.body().is_some(){seq![(zero(),self.body().unwrap())]}else{Seq::empty()}
    }
    pub open spec fn owners(&self,next:&Self)->bool{
        next.grant()==self.grant() && next.endpoint()==self.endpoint() && next.connected()==self.connected() && next.history()==self.history()
    }
    pub open spec fn wire(&self,next:&Self)->bool{
        next.socket()==self.socket() && next.state()==self.state() && next.body()==self.body() && next.read_once()==self.read_once() && next.values()==self.values()
    }
    #[verifier::type_invariant]
    spec fn wf(&self)->bool{
        &&& self.grant().is_some()==self.endpoint().is_some()
        &&& (self.grant() matches Some(g) ==> g.request_id()==zero()@ && g.address()==(self.endpoint().unwrap().attempt,self.endpoint().unwrap().context))
        &&& (self.connected() matches Some(p) ==> p.valid() && p.id()==zero() && self.grant()==Some(p.account().grant()) && self.history().is_none())
        &&& (self.history() matches Some(h) ==> self.grant().is_some() && self.body().is_some() && h.valid(self.grant().unwrap(),zero(),self.body().unwrap()))
    }
}
pub open spec fn zero()->[u8;8]{[0u8,0,0,0,0,0,0,0]}
impl<'b,H:Checkpoint> PrivatePort<H> for Deferred<'b>{
    open spec fn address(&self)->nat{self.socket() as nat}
    open spec fn submitted(&self)->Seq<([u8;8],Seq<u8>)>{self.submissions()}
    open spec fn delivered(&self)->Seq<Seq<u8>>{self.values()}
    open spec fn same_receiver(&self,next:&Self)->bool{self.owners(next) && self.body()==next.body() && self.state()==next.state()}
    open spec fn completed(&self,next:&Self,v:PrivateResult<H>)->bool{
        self.owners(next) && next.socket()==self.socket() && self.body()==next.body() && self.state()==next.state() &&
        v.order().home()==self.socket() && v.order().id()==zero() && v.order().request().skip(9)==self.body().unwrap() &&
        next.values()==self.values().push(v.response().produced().bytes())
    }
    fn read(&mut self)->(r:Option<Submission>){
        proof {use_type_invariant(&*self);}
        if self.read{return None;}
        let Some(Prompt::Ready(source,buffers))=&self.input else{return None;};
        let mut body=Vec::new();body.extend_from_slice(source.as_slice());assert(body@ =~= source@);
        self.read=true;
        let id=[0u8;8];assert(id==zero());assert(self.submissions() =~= old(self).submissions().push((id,body@)));
        Some(Submission{id,body,buffers:*buffers})
    }
    fn complete(&mut self,v:PrivateResult<H>){
        proof {use_type_invariant(&*self);}
        let b=v.record();let mut value=Vec::new();value.extend_from_slice(b);assert(value@ =~= b@);
        let mut values=Vec::new();std::mem::swap(&mut self.outputs,&mut values);values.push(value);self.outputs=values;
        assert forall|i:int| 0<=i<self.values().len() implies #[trigger] self.values()[i]==old(self).values().push(b@)[i] by {
            if i<old(self).outputs.len(){assert(self.outputs@[i]==old(self).outputs@[i]);}else{assert(self.outputs@[i]==value);}
        }
        assert(self.values() =~= old(self).values().push(b@));
    }
}
pub fn open<'p,'b,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&mut Sessions<'p,C,N,R,H,Deferred<'b>>,checker:C,policy:policy::Policy<'p>,nonce:[u8;32],capacity:usize)->(s:usize)
    requires old(app).valid(),ensures final(app).valid(),s==old(app).seats().len(),final(app).seats().drop_last()==old(app).seats(),
    ({let at=final(app).seats()[s as int];let p=at.port(); &&& at.home()==s && at.account() is Idle && p.socket()==s
        &&& p.state()==InputState::Waiting && !p.read_once() && p.body().is_none() && p.values().len()==0
        &&& p.connected().is_none() && p.history().is_none() && p.grant().is_none() && p.endpoint().is_none()}),
{
    let home=app.seats.len();let p=Deferred{home,input:None,read:false,outputs:Vec::new(),accepted:None,history:None,bound:None,grant:Ghost(None)};
    app.open(checker,policy,nonce,capacity,p)
}
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum Admission {Waiting,Bound,Declined,Admitted}
pub fn admit<'p,'b,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,
    G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler>(
    app:&mut Sessions<'p,C,N,R,H,Deferred<'b>>,s:usize,l:&mut Ledger<'b,G,P,D,X,A>,reg:&Registrar<'b>,pool:&mut Pool<X>,handler:A)
    ->(out:(Admission,Option<(ServicePort<'b>,usize)>)) where G::Reply:SecondReply,
    requires old(app).valid(),old(l).valid(),old(pool).valid(),handler.ready(),
    ensures final(app).valid(),final(l).valid(),final(pool).valid(),final(app).hub()==old(app).hub(),
        final(app).seats().len()==old(app).seats().len(),
        forall|i:int| 0<=i<old(app).seats().len() && i!=s ==> #[trigger] final(app).seats()[i]==old(app).seats()[i],
        out.1.is_some()==(out.0==Admission::Admitted),
        (out.0==Admission::Waiting)==(s>=old(app).seats().len() || old(app).hub().slots()[s as int].view().phase!=SocketPhase::Connected),
        (out.0==Admission::Bound)==(s<old(app).seats().len() && old(app).hub().slots()[s as int].view().phase==SocketPhase::Connected && old(app).seats()[s as int].port().endpoint().is_some()),
        (out.0==Admission::Waiting || out.0==Admission::Bound) ==> *final(l)==*old(l) && *final(pool)==*old(pool),
        out.0!=Admission::Admitted ==> final(app).seats()==old(app).seats() && final(l).log()==old(l).log() &&
            final(l).base().view()==old(l).base().view() && final(pool).rows()==old(pool).rows(),
        out.1 matches Some((srv,w)) ==> ({
            let p=final(app).seats()[s as int].port();let g=srv.binding();let ep=p.endpoint().unwrap();let b=old(app).seats()[s as int];
            &&& p.grant()==Some(g) && p.connected().is_some() && p.connected().unwrap().account().grant()==g && p.connected().unwrap().valid()
            &&& p.endpoint().is_some() && authenticated(*old(app),s,ep) && p.history().is_none() && g.request_id()==zero()@
            &&& old_origin(*old(l),*final(l),*old(pool),*final(pool),g,ep.attempt,ep.context,ep.request as usize,w)
            &&& final(l).base().view().at(w).limit()==ep.response
            &&& b.port().wire(&p) && final(app).seats()[s as int].account()==b.account() && final(app).seats()[s as int].home()==b.home()
        }),
{
    let Some(ep)=app.hub.connected(s) else{return (Admission::Waiting,None);};
    if app.seats[s].port.bound.is_some(){return (Admission::Bound,None);}
    let id=[0u8;8];assert(id==zero());
    let Some((handle,service,w))=super::connect(l,reg,pool,ep.attempt,ep.context,handler,id,ep.request as usize,ep.response as usize) else{return (Admission::Declined,None);};
    let before=Ghost(*app);let p=&mut app.seats[s].port;
    proof {use_type_invariant(&*p);}
    let mut outputs=Vec::new();std::mem::swap(&mut p.outputs,&mut outputs);
    *p=Deferred{home:p.home,input:p.input.take(),read:p.read,outputs,accepted:Some(Box::new(handle)),history:None,bound:Some(ep),grant:Ghost(Some(service.binding()))};
    proof {app.keep(&before@,Some(s));app.establish();}
    (Admission::Admitted,Some((service,w)))
}
}

verus! {
/// Private input may block. Only a returned read/validation/encoding is represented here.
pub trait PromptSource {
    spec fn returns(&self)->Seq<Option<Seq<u8>>>;
    fn finish(&mut self)->(r:Option<Vec<u8>>)
        ensures final(self).returns()==old(self).returns().push(match r{Some(v)=>Some(v@),None=>None});
}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum PromptResult{Waiting,Already,Ready,Oversize,Stopped}
pub fn prompt<'p,'b,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,S:PromptSource>(
    app:&mut Sessions<'p,C,N,R,H,Deferred<'b>>,s:usize,source:&mut S)->(r:PromptResult)
    requires old(app).valid(),ensures final(app).valid(),final(app).hub()==old(app).hub(),
        final(app).seats().len()==old(app).seats().len(),
        forall|i:int| 0<=i<old(app).seats().len() && i!=s ==> #[trigger] final(app).seats()[i]==old(app).seats()[i],
        (r==PromptResult::Waiting)==(s>=old(app).seats().len() || old(app).hub().slots()[s as int].view().phase!=SocketPhase::Connected),
        (r==PromptResult::Already)==(s<old(app).seats().len() && old(app).hub().slots()[s as int].view().phase==SocketPhase::Connected && old(app).seats()[s as int].port().state()!=InputState::Waiting),
        (r==PromptResult::Waiting || r==PromptResult::Already) ==> *final(source)==*old(source) && final(app).seats()==old(app).seats(),
        if r!=PromptResult::Waiting && r!=PromptResult::Already {
            let b=old(app).seats()[s as int];let n=final(app).seats()[s as int];let p=b.port();let t=n.port();
            &&& p.state()==InputState::Waiting && p.owners(&t) && n.account()==b.account() && n.home()==b.home() && n.initial()==b.initial()
            &&& p.socket()==t.socket() && t.read_once()==p.read_once() && t.values()==p.values()
            &&& final(source).returns()==old(source).returns().push(t.body())
            &&& (r==PromptResult::Stopped)==t.body().is_none() && (r==PromptResult::Stopped)==(t.state()==InputState::Stopped)
            &&& (r==PromptResult::Oversize)==(t.state()==InputState::Oversize) && (r==PromptResult::Ready)==(t.state()==InputState::Ready)
            &&& exists|ep:Endpoint| #[trigger] authenticated(*old(app),s,ep) && (t.body() matches Some(v) ==> (r==PromptResult::Ready)==(v.len()<=ep.request as nat))
        }else{true},
{
    let Some(ep)=app.hub.connected(s) else{return PromptResult::Waiting;};
    if app.seats[s].port.input.is_some(){return PromptResult::Already;}
    let before=Ghost(*app);let p=&mut app.seats[s].port;
    proof {use_type_invariant(&*p);assert(authenticated(before@,s,ep));}
    let r=match source.finish(){
        None=>{p.input=Some(Prompt::Stopped);PromptResult::Stopped},
        Some(b) if b.len()>ep.request as usize=>{p.input=Some(Prompt::Oversize(b));PromptResult::Oversize},
        Some(b)=>{
            let n=b.len();assert(n<=61440);let buffers=Buffers{record:n+9,encrypted:n+25,incoming:61466,plaintext:ep.response as usize+10};
            p.input=Some(Prompt::Ready(b,buffers));PromptResult::Ready
        }
    };
    proof {app.keep(&before@,Some(s));app.establish();}
    r
}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum OldSubmit{Unbound,Already,Waiting,Stopped,Declined,Accepted}
pub fn submit_old<'p,'b,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,
    G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler>(
    app:&mut Sessions<'p,C,N,R,H,Deferred<'b>>,s:usize,l:&mut Ledger<'b,G,P,D,X,A>)->(r:OldSubmit) where G::Reply:SecondReply,
    requires old(app).valid(),old(l).valid(),ensures final(app).valid(),final(l).valid(),final(app).hub()==old(app).hub(),
        final(app).seats().len()==old(app).seats().len(),
        forall|i:int| 0<=i<old(app).seats().len() && i!=s ==> #[trigger] final(app).seats()[i]==old(app).seats()[i],
        r!=OldSubmit::Accepted ==> final(app).seats()==old(app).seats() && final(l).log()==old(l).log(),
        !matches!(r,OldSubmit::Accepted|OldSubmit::Declined) ==> *final(l)==*old(l),
        if s<old(app).seats().len(){let b=old(app).seats()[s as int];let n=final(app).seats()[s as int];let p=b.port();let t=n.port();
            &&& p.wire(&t) && b.account()==n.account() && b.home()==n.home() && b.initial()==n.initial() && t.grant()==p.grant() && t.endpoint()==p.endpoint()
            &&& (r==OldSubmit::Accepted ==> p.connected().is_some() && t.connected().is_none() && t.history().is_some() &&
                t.history().unwrap().pending().is_some() && t.history().unwrap().pending().unwrap().account().grant()==p.grant().unwrap() &&
                t.history().unwrap().pending().unwrap().body()==p.body().unwrap() &&
                final(l).log()==old(l).log().push(Event::Submit(p.grant().unwrap(),p.body().unwrap())))
            &&& (r==OldSubmit::Already)==p.history().is_some()
            &&& (r==OldSubmit::Unbound)==(p.history().is_none() && p.connected().is_none())
            &&& (r==OldSubmit::Waiting)==(p.connected().is_some() && p.state()==InputState::Waiting)
            &&& (r==OldSubmit::Stopped)==(p.connected().is_some() && p.state()==InputState::Stopped)
            &&& (r==OldSubmit::Declined ==> p.connected().is_some() && t.connected()==p.connected() && p.body().is_some())
        }else{r==OldSubmit::Unbound},
{
    if s>=app.seats.len(){return OldSubmit::Unbound;}
    let before=Ghost(*app);let p=&mut app.seats[s].port;
    proof {use_type_invariant(&*p);}
    if p.history.is_some(){return OldSubmit::Already;}
    if p.accepted.is_none(){return OldSubmit::Unbound;}
    let bytes=match &p.input{None=>return OldSubmit::Waiting,Some(Prompt::Stopped)=>return OldSubmit::Stopped,
        Some(Prompt::Ready(b,_))|Some(Prompt::Oversize(b))=>b};
    let mut body=Vec::new();body.extend_from_slice(bytes);assert(body@ =~= bytes@);
    let handle=p.accepted.take().unwrap();
    let r=match (*handle).submit(l,body){
        Ok(row)=>{p.history=Some(Box::new(History::from_accepted(row)));OldSubmit::Accepted},
        Err(row)=>{p.accepted=Some(Box::new(row));OldSubmit::Declined},
    };
    proof {
        app.keep(&before@,Some(s));app.establish();
        if r!=OldSubmit::Accepted{assert(app.seats() =~= before@.seats());}
    }
    r
}
pub fn send<'p,'b,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&mut Sessions<'p,C,N,R,H,Deferred<'b>>,s:usize)->(r:Outcome)
    requires old(app).valid(),ensures final(app).valid(),final(app).seats().len()==old(app).seats().len(),
        forall|i:int| 0<=i<old(app).seats().len() && i!=s ==> #[trigger] final(app).seats()[i]==old(app).seats()[i],
        if s<old(app).seats().len(){let b=old(app).seats()[s as int];let n=final(app).seats()[s as int];let p=b.port();let t=n.port();
            &&& p.owners(&t) && p.state()==t.state() && p.body()==t.body()
            &&& (p.state()==InputState::Waiting ==> r==Outcome::Waiting && *final(app)==*old(app))
            &&& (matches!(p.state(),InputState::Stopped|InputState::Oversize) ==> r==Outcome::Refused && *final(app)==*old(app))
            &&& (r==Outcome::Published ==> p.state()==InputState::Ready && !p.read_once() && t.read_once() && p.body().is_some() &&
                (n.account() matches V2Account::Active(w) && w.order().id()==zero() && w.order().home()==b.home() &&
                    w.order().socket()==s && w.order().request()==seq![1u8]+zero()@+p.body().unwrap()))
        }else {r==Outcome::Waiting && *final(app)==*old(app)},
{
    if s>=app.seats.len(){return Outcome::Waiting;}
    match &app.seats[s].port.input{None=>return Outcome::Waiting,Some(Prompt::Stopped)|Some(Prompt::Oversize(_))=>return Outcome::Refused,_=>{}}
    let r=app.submit(s);
    proof {
        if r==Outcome::Published{
            let p=old(app).seats()[s as int].port();let n=app.seats()[s as int];let o=n.account()->Active_0.order();
            assert(o.valid());
            assert(o.request().take(9) =~= seq![1u8]+o.id()@);
            assert(o.request()==o.request().take(9)+o.request().skip(9));
        }
    }
    r
}
}

verus! {
/// Poll the same affine account after its own accepted Submit, independently of the V2 receipt.
pub fn original<'p,'b,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,
    G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler>(
    app:&mut Sessions<'p,C,N,R,H,Deferred<'b>>,s:usize,l:&mut Ledger<'b,G,P,D,X,A>)->(r:Ghost<LegacyStep>) where G::Reply:SecondReply,
    requires old(app).valid(),old(l).valid(),ensures final(app).valid(),final(l).valid(),final(app).hub()==old(app).hub(),
        final(app).seats().len()==old(app).seats().len(),r@.authorized==completion_delta(old(l).log(),final(l).log()),
        forall|i:int| 0<=i<old(app).seats().len() && i!=s ==> #[trigger] final(app).seats()[i]==old(app).seats()[i],
        r@.returned.is_none() ==> final(app).seats()==old(app).seats(),
        if s<old(app).seats().len(){let b=old(app).seats()[s as int];let n=final(app).seats()[s as int];let p=b.port();let t=n.port();
            &&& p.wire(&t) && n.account()==b.account() && n.home()==b.home() && n.initial()==b.initial()
            &&& t.grant()==p.grant() && t.endpoint()==p.endpoint() && t.connected()==p.connected()
            &&& if let Some(h)=p.history(){t.history().is_some() && super::retry_private_port::attempted(h,t.history().unwrap(),*old(l),*final(l),r@)}
                else{p==t && r@==super::retry_private_port::quiet() && *final(l)==*old(l)}
        }else{r@==super::retry_private_port::quiet() && *final(l)==*old(l)},
{
    if s>=app.seats.len(){return Ghost(super::retry_private_port::quiet());}
    let before=Ghost(*app);let p=&mut app.seats[s].port;
    proof {use_type_invariant(&*p);}
    let old=Ghost(*p);let Some(mut h)=p.history.take() else{return Ghost(super::retry_private_port::quiet());};
    let step=h.poll(l,Ghost(p.grant().unwrap()),Ghost(zero()),Ghost(p.body().unwrap()));
    p.history=Some(h);
    proof {
        app.keep(&before@,Some(s));app.establish();
        if step@.returned.is_none(){assert(*p==old@);assert(app.seats() =~= before@.seats());}
    }
    step
}
}
