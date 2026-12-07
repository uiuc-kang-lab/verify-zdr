//! Registered ordinary corrupt algorithms in the common timed protocol.
use vstd::prelude::*;
use crate::{joint as g,mixed as m,pending,timed,wire_port as wire};
verus! {

pub struct Command {pub id:nat,pub data:m::Bytes}
pub enum Output {Denied(Command),Ran(Command,Option<m::Bytes>)}
pub type Event=timed::Visible<Output>;
pub type Full=g::History<Event>;
pub struct Config {
    pub parties:m::Context,
    pub recipients:Map<g::Address,nat>,
    pub encode:spec_fn(Seq<Event>,Command)->m::History,
    pub preparation:spec_fn(Seq<Event>,Command)->m::Trace,
}
pub struct Local {
    pub saved:Map<nat,m::Bytes>,pub inbox:Map<nat,Seq<g::PrivateReply>>,pub seen:Seq<Event>,pub work:m::Trace,
}
#[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(C)]
pub struct Ports<B,C>{
    pub call:spec_fn(B,timed::Mode,wire::Read,C)->(B,pending::Event),
    pub observe:spec_fn(B,Event)->B,
}
pub type System<B>=(B,Local);
pub open spec fn initial(c:Config)->Local {
    Local{saved:c.parties.initial,inbox:Map::empty(),seen:seq![],work:seq![]}
}
pub open spec fn valid(c:Config,p:m::Program)->bool{
    &&& m::fixed(c.parties,p)
    &&& forall|address:g::Address|c.recipients.contains_key(address) ==> c.parties.corrupt.contains_key(#[trigger] c.recipients[address])
}
pub open spec fn registered(c:Config,p:m::Program,idx:Seq<crate::addressed::Address>)->bool{
    &&& valid(c,p) && idx.len()==p.len()
    &&& forall|i:int|0<=i<idx.len() ==> !c.recipients.contains_key((#[trigger] idx[i].attempt,idx[i].context))
}
pub open spec fn mail(s:Local,id:nat)->Seq<g::PrivateReply>{
    if s.inbox.contains_key(id){s.inbox[id]}else{seq![]}
}
pub open spec fn post(c:Config,s:Local,items:Seq<g::PrivateReply>)->Local decreases items.len(){
    if items.len()==0{s}else{
        let earlier=post(c,s,items.drop_last());let item=items.last();
        if c.recipients.contains_key(item.address){
            let id=c.recipients[item.address];
            Local{inbox:earlier.inbox.insert(id,mail(earlier,id).push(item)),work:earlier.work.push(m::Op::Local),..earlier}
        }else{earlier}
    }
}
pub proof fn routed(c:Config,s:Local,items:Seq<g::PrivateReply>,id:nat)
    ensures post(c,s,items).seen==s.seen && post(c,s,items).saved==s.saved,
        mail(post(c,s,items),id)==mail(s,id)+items.filter(|r:g::PrivateReply|
            c.recipients.contains_key(r.address) && c.recipients[r.address]==id),
    decreases items.len(),
{
    let accept=|r:g::PrivateReply| c.recipients.contains_key(r.address) && c.recipients[r.address]==id;
    if items.len()>0{
        let prev=items.drop_last();let last=items.last();routed(c,s,prev,id);
        assert(items =~= prev.push(last));prev.lemma_filter_push(last,accept);
        assert((mail(s,id)+prev.filter(accept)).push(last) =~= mail(s,id)+prev.filter(accept).push(last));
    }else{assert(items.filter(accept).len()==0);assert(mail(s,id)+items.filter(accept) =~= mail(s,id));}
}
pub open spec fn invoke(c:Config,s:Local,a:Command)->(Local,Output){
    let id=a.id;let work=s.work+(c.preparation)(s.seen,a);
    if !c.parties.corrupt.contains_key(id) || !s.saved.contains_key(id){(Local{work,..s},Output::Denied(a))}
    else{
        let p=c.parties.corrupt[id];let own=s.saved[id];let pending=mail(s,id);
        let past=(c.encode)(s.seen,a);
        let (result,authorized_work)=if pending.len()>0{
            (match pending[0].reply{g::Reply::Record(bytes)=>Some(bytes),_=>None},seq![m::Op::Local])
        }else{(p.authorize)(own,p.input,past)};
        let act=(p.step)(own,p.input,result,past);
        let inbox=if pending.len()>0{s.inbox.insert(id,pending.skip(1))}else{s.inbox};
        (Local{saved:s.saved.insert(id,act.next),inbox,work:work+authorized_work+act.work,..s},Output::Ran(a,act.out))
    }
}
pub proof fn isolated(c:Config,a:Command,x:Local,y:Local)
    requires x.seen==y.seen,x.saved.contains_key(a.id),y.saved.contains_key(a.id),x.saved[a.id]==y.saved[a.id],mail(x,a.id)==mail(y,a.id),
    ensures invoke(c,x,a).1==invoke(c,y,a).1,invoke(c,x,a).0.saved[a.id]==invoke(c,y,a).0.saved[a.id],
        forall|other:nat|other!=a.id && x.saved.contains_key(other) ==> #[trigger] invoke(c,x,a).0.saved[other]==x.saved[other]
            && mail(invoke(c,x,a).0,other)==mail(x,other),
{}
pub open spec fn observe(s:Local,e:Event)->Local {Local{seen:s.seen.push(e),..s}}
pub open spec fn policy<B,C>(c:Config,b:Ports<B,C>)->timed::Policy<System<B>,Command,Output,C>{
    timed::Policy{
        call:|s:System<B>,m:timed::Mode,k:wire::Read,coin:C|{let(t,e)=(b.call)(s.0,m,k,coin);((t,s.1),e)},
        extra:|s:System<B>,a:Command,_:C|{let(t,e)=invoke(c,s.1,a);((s.0,t),e)},
        observe:|s:System<B>,e:Event|((b.observe)(s.0,e),observe(s.1,e)),
        corrupt:c.recipients.dom(),deliver:|s:System<B>,r:Seq<g::PrivateReply>|(s.0,post(c,s.1,r)),
    }
}
pub open spec fn command(out:Output)->Command{match out{Output::Denied(a)=>a,Output::Ran(a,_)=>a}}
pub open spec fn next(c:Config,s:Local,row:g::Round<Event>)->Local {
    let after=match row.public{timed::Visible::Extra(out)=>invoke(c,s,command(out)).0,_=>s};
    observe(post(c,after,row.private),row.public)
}
pub open spec fn replay(c:Config,h:Full)->Local decreases h.len(){
    if h.len()==0{initial(c)}else{next(c,replay(c,h.drop_last()),h.last())}
}
pub struct Observer{
    pub env:g::Env<Event,g::Bytes>,pub host:g::Host<Event,timed::Action<Command>>,
    pub vote:spec_fn(Full,Map<nat,m::Bytes>,Map<nat,Seq<g::PrivateReply>>)->(bool,m::Trace),
}
pub open spec fn protocol(c:Config,z:Observer)->timed::Protocol<Command,Output>{
    timed::Protocol{env:z.env,host:z.host,test:|h:Full|{let a=replay(c,h);(z.vote)(h,a.saved,a.inbox).0}}
}

pub proof fn selected_mail(c:Config,s:Local,items:Seq<g::PrivateReply>)
    ensures post(c,s,items.filter(|r:g::PrivateReply|c.recipients.contains_key(r.address)))==post(c,s,items),
    decreases items.len(),
{
    if items.len()>0{
        let predicate=|r:g::PrivateReply|c.recipients.contains_key(r.address);
        let pre=items.drop_last();let x=items.last();selected_mail(c,s,pre);
        assert(items =~= pre.push(x));pre.lemma_filter_push(x,predicate);
        if predicate(x){assert(pre.filter(predicate).push(x).drop_last() =~= pre.filter(predicate));}
    }
}
pub proof fn noted<S,B,C>(c:Config,b:Ports<B,C>,s:S,t:System<B>,v:Event,pri:Seq<g::PrivateReply>)
    ensures timed::note(policy(c,b),s,t,v,pri).0.1.1==observe(post(c,t.1,pri),v),
        timed::note(policy(c,b),s,t,v,pri).2==pri,
{
    selected_mail(c,t.1,pri);
}
pub proof fn returned<S,K,B,C>(c:Config,b:Ports<B,C>,core:g::World<S,K,crate::schedule::Public,g::Bytes,crate::schedule::Action>,
    s:S,t:System<B>,k:wire::Read,e:pending::Event,signal:g::Bytes,coin:K,physical:bool)
    ensures ({
        let out=timed::returned(core,policy(c,b),s,t,k,e,signal,coin,physical);
        &&& !(out.1 is Extra) && out.0.1.1==observe(post(c,t.1,out.2),out.1)
    }),
{
    match e{
        pending::Event::Wait(j) if j==k=>noted(c,b,s,t,timed::Visible::Wait(k),seq![]),
        pending::Event::Complete(j,v) if j==k && v.fits(k)=>{
            let(n,p,r)=core(s,signal,crate::schedule::Action::Read(pending::query(k)),coin);
            noted(c,b,n,t,timed::Visible::Returned(k,if physical{crate::schedule::Public::Read(pending::query(k),v.answer())}else{p}),r);
        },
        pending::Event::Fault(j) if j==k=>noted(c,b,s,t,timed::Visible::Fault(k),seq![]),
        _=>noted(c,b,s,t,timed::Visible::Denied,seq![]),
    }
}
pub proof fn delegated<S,K,B,C>(c:Config,b:Ports<B,C>,core:g::World<S,K,crate::schedule::Public,g::Bytes,crate::schedule::Action>,
    mem:spec_fn(S)->crate::ideal::Memory,s:S,t:System<B>,m:timed::Mode,k:wire::Read,signal:g::Bytes,coin:(K,C),physical:bool)
    ensures ({
        let out=timed::delegated(core,mem,policy(c,b),(s,t),m,k,signal,coin,physical);
        &&& !(out.1 is Extra) && out.0.1.1==observe(post(c,t.1,out.2),out.1)
    }),
{
    if wire::query(mem(s),pending::query(k))==Some(k){
        let(d,e)=(b.call)(t.0,m,k,coin.1);
        returned(c,b,core,s,(d,t.1),k,e,signal,coin.0,physical);
    }else{noted(c,b,s,t,timed::Visible::Denied,seq![]);}
}
pub proof fn reached<S,K,B,C>(c:Config,b:Ports<B,C>,core:g::World<S,K,crate::schedule::Public,g::Bytes,crate::schedule::Action>,
    mem:spec_fn(S)->crate::ideal::Memory,s:S,t:System<B>,act:timed::Action<Command>,signal:g::Bytes,coin:(K,C),h:Full,physical:bool)
    requires t.1==replay(c,h),
    ensures ({
        let out=timed::lift(core,mem,policy(c,b),physical)((s,t),signal,act,coin);
        out.0.1.1==replay(c,h.push(g::Round{signal,public:out.1,private:out.2}))
    }),
{
    let out=timed::lift(core,mem,policy(c,b),physical)((s,t),signal,act,coin);
    let row=g::Round{signal,public:out.1,private:out.2};assert(h.push(row).drop_last() =~= h);
    match act{
        timed::Action::Begin(k)=>delegated(c,b,core,mem,s,t,timed::Mode::Begin,k,signal,coin,physical),
        timed::Action::Poll(k)=>delegated(c,b,core,mem,s,t,timed::Mode::Poll,k,signal,coin,physical),
        timed::Action::Ordinary(crate::schedule::Action::Read(q)) if wire::query(mem(s),q).is_some()=>noted(c,b,s,t,timed::Visible::Denied,seq![]),
        timed::Action::Ordinary(x)=>{let(n,p,r)=core(s,signal,x,coin.0);noted(c,b,n,t,timed::Visible::Ordinary(p),r);},
        timed::Action::Extra(x)=>{let(l,p)=invoke(c,t.1,x);assert(command(p)==x);noted(c,b,s,(t.0,l),timed::Visible::Extra(p),seq![]);},
        timed::Action::Halt=>noted(c,b,s,t,timed::Visible::Halt,seq![]),
    }
}
}
