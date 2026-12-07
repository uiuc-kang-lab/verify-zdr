//! Extend the stopped application observer at the original actor/history boundary.
use vstd::prelude::*;
use confined_boundary::stream::Raw;
use crate::{actors as a,demand as d,joint as g,mixed as m,pending,schedule,timed,wire_port::Read,work};
verus! {
pub struct Physical {pub ticket:Read,pub cut:usize,pub demand:usize,pub returned:d::RawRow}
pub enum Event {Physical(Physical),Application(a::Event)}
pub type Full=g::History<Event>;
pub type Public=g::HostHistory<Event>;
pub enum Choice {Receive(Read),Finish(Read),Original(timed::Action<a::Command>)}
pub struct Observer {
    pub env:spec_fn(Full)->(Option<(g::Bytes,g::Bytes)>,m::Trace),
    pub host:spec_fn(Public,g::Bytes)->(Choice,m::Trace),
    pub vote:spec_fn(Full,Map<nat,m::Bytes>,Map<nat,Seq<g::PrivateReply>>)->(bool,m::Trace),
}
pub open spec fn project(h:Full)->a::Full decreases h.len() {
    if h.len()==0 {seq![]}else{
        let p=project(h.drop_last());let r=h.last();
        match r.public {Event::Physical(_)=>p,
            Event::Application(e)=>p.push(g::Round{signal:r.signal,public:e,private:r.private})}
    }
}
pub open spec fn public(h:Public)->g::HostHistory<a::Event> decreases h.len(){
    if h.len()==0 {seq![]}else{let p=public(h.drop_last());let r=h.last();
        match r.1 {Event::Physical(_)=>p,Event::Application(e)=>p.push((r.0,e))}}
}
pub proof fn projects(h:Full)
    ensures public(g::host_history(h))==g::host_history(project(h)),
    decreases h.len(),
{
    if h.len()>0 {
        let p=h.drop_last();projects(p);let r=h.last();
        assert(g::host_history(h).drop_last() =~= g::host_history(p));
        assert(g::host_history(h).last()==(r.signal,r.public));
        if let Event::Application(e)=r.public {
            assert(g::host_history(project(h)) =~= g::host_history(project(p)).push((r.signal,e)));
        }
    }
}
pub open spec fn lift(z:a::Observer)->Observer{
    Observer{env:|h:Full|((z.env)(project(h)),seq![]),
        host:|h:Public,s| (Choice::Original((z.host)(public(h),s)),seq![]),
        vote:|h:Full,s,i|(z.vote)(project(h),s,i)}
}
pub open spec fn turn(z:Observer,h:Full)->(Option<(g::Bytes,g::Bytes,Choice)>,m::Trace){
    let e=(z.env)(h);match e.0{
        None=>(None,e.1),Some((input,signal))=>{let host=(z.host)(g::host_history(h),signal);
            (Some((input,signal,host.0)),e.1+host.1)}
    }
}
pub open spec fn row(signal:g::Bytes,p:Physical)->g::Round<Event>{
    g::Round{signal,public:Event::Physical(p),private:seq![]}
}
pub open spec fn ordinary(signal:g::Bytes,e:a::Event,delivered:Seq<g::PrivateReply>)->g::Round<Event>{
    g::Round{signal,public:Event::Application(e),private:delivered}
}
pub open spec fn width(p:Physical)->nat{match p.returned {d::RawRow::Bytes(b)=>b.len() as nat,_=>0}}
pub open spec fn copies(p:Physical)->m::Trace {Seq::new(1+width(p),|_|m::Op::Local)}
pub open spec fn accounting(h:Full)->m::Trace decreases h.len(){
    if h.len()==0 {seq![]}else{let w=accounting(h.drop_last());
        match h.last().public {Event::Physical(p)=>w+copies(p),_=>w}}
}
pub open spec fn decisions(z:Observer,h:Full)->m::Trace decreases h.len(){
    if h.len()==0{seq![]}else{let prior=h.drop_last();decisions(z,prior)+turn(z,prior).1}
}
// A stopped environment consultation pays its own trace. A fuel cut performs no consultation.
pub open spec fn score(c:a::Config,z:Observer,h:Full,consulted_stop:bool)->(bool,m::Trace){
    let local=a::replay(c,project(h));let v=(z.vote)(h,local.saved,local.inbox);
    (v.0,local.work+local.work+v.1+decisions(z,h)+accounting(h)+(if consulted_stop{(z.env)(h).1}else{seq![]}))
}
pub proof fn no_controller_cost(z:a::Observer,h:Full)
    ensures decisions(lift(z),h)==seq![],decreases h.len(),
{if h.len()>0{no_controller_cost(z,h.drop_last());}}
pub proof fn compatibility(c:a::Config,z:a::Observer,h:Full)
    ensures ({
        let prior=project(h);let local=a::replay(c,prior);let decision=(z.vote)(prior,local.saved,local.inbox);
        &&& turn(lift(z),h).1==seq![]
        &&& match (z.env)(prior) {
            None=>turn(lift(z),h).0.is_none(),
            Some((b,s))=>turn(lift(z),h).0==Some((b,s,Choice::Original((z.host)(g::host_history(prior),s)))),
        }
        &&& score(c,lift(z),h,false).0==(a::protocol(c,z).test)(prior)
        &&& score(c,lift(z),h,false).1==(local.work+local.work+decision.1)+accounting(h)
    }),
{projects(h);no_controller_cost(z,h);}

// The physical witness is produced by demand::dispatch. Every consumed edge checks
// its touched lane, operation and original ticket against the previously chosen turn.
pub open spec fn physical<S:Raw>(z:Observer,h:Full,before:Seq<d::Lane<S>>,after:Seq<d::Lane<S>>,o:d::Observation)
    ->Option<g::Round<Event>> {
    match (turn(z,h).0,o) {
        (Some((_,s,Choice::Receive(k))),d::Observation::Raw(j,cut,demand,r)) if k==j &&
            d::edge(before,after,k,d::Action::Receive,o)=>Some(row(s,Physical{ticket:j,cut,demand,returned:r})),
        _=>None,
    }
}
pub proof fn reached<S:Raw>(z:Observer,h:Full,before:Seq<d::Lane<S>>,after:Seq<d::Lane<S>>,o:d::Observation,c:a::Config)
    requires physical(z,h,before,after,o).is_some(),
    ensures ({
        let r=physical(z,h,before,after,o).unwrap();let p=r.public->Physical_0;let n=h.push(r);
        &&& r.public is Physical && r.private.len()==0 && project(n)==project(h)
        &&& a::replay(c,project(n))==a::replay(c,project(h))
        &&& g::host_history(n)==g::host_history(h).push((r.signal,Event::Physical(p)))
        &&& accounting(n)==accounting(h)+copies(p)
        &&& o==d::Observation::Raw(p.ticket,p.cut,p.demand,p.returned)
        &&& match p.returned {d::RawRow::Bytes(bytes)=>after[p.ticket.socket as int].received()==
            before[p.ticket.socket as int].received()+bytes@,_=>true}
    }),
{
    let r=physical(z,h,before,after,o).unwrap();
    assert(h.push(r).drop_last() =~= h);
    assert(g::host_history(h.push(r)) =~= g::host_history(h).push((r.signal,r.public)));
}
// Drive the historical completion transition exactly once on an actual successful
// finish edge. The original core supplies all the private replies.
pub open spec fn completed<S:Raw,T,K,B,C>(z:Observer,h:Full,before:Seq<d::Lane<S>>,after:Seq<d::Lane<S>>,o:d::Observation,
    core:g::World<T,K,schedule::Public,g::Bytes,schedule::Action>,c:a::Config,ports:a::Ports<B,C>,state:T,actor:a::System<B>,coin:K)
    ->Option<((T,a::System<B>),g::Round<Event>)>{
    match (turn(z,h).0,o){
        (Some((input,signal,Choice::Finish(k))),d::Observation::Complete(j,v)) if j==k &&
            d::edge(before,after,k,d::Action::Finish,o)=>{
            let t=timed::returned(core,a::policy(c,ports),state,actor,k,pending::Event::Complete(k,v),input,coin,true);
            Some((t.0,ordinary(signal,t.1,t.2)))
        },_=>None,
    }
}
pub proof fn delivered<S:Raw,T,K,B,C>(z:Observer,h:Full,before:Seq<d::Lane<S>>,after:Seq<d::Lane<S>>,k:Read,v:pending::Returned,
    core:g::World<T,K,schedule::Public,g::Bytes,schedule::Action>,c:a::Config,ports:a::Ports<B,C>,state:T,actor:a::System<B>,coin:K)
    requires actor.1==a::replay(c,project(h)),completed(z,h,before,after,d::Observation::Complete(k,v),core,c,ports,state,actor,coin).is_some(),
    ensures ({
        let t=completed(z,h,before,after,d::Observation::Complete(k,v),core,c,ports,state,actor,coin).unwrap();
        let b=turn(z,h).0.unwrap().0;let signal=turn(z,h).0.unwrap().1;
        let orig=core(state,b,schedule::Action::Read(pending::query(k)),coin);
        let e=timed::Visible::Returned(k,schedule::Public::Read(pending::query(k),v.answer()));
        &&& t.1==ordinary(signal,e,orig.2) && t.0.0==orig.0
        &&& t.0.1.1==a::replay(c,project(h.push(t.1)))
        &&& project(h.push(t.1))==project(h).push(g::Round{signal,public:e,private:orig.2})
        &&& accounting(h.push(t.1))==accounting(h)
    }),
{
    let o=d::Observation::Complete(k,v);let t=completed(z,h,before,after,o,core,c,ports,state,actor,coin).unwrap();
    assert(h.push(t.1).drop_last() =~= h);
    let input=turn(z,h).0.unwrap().0;
    a::returned(c,ports,core,state,actor,k,pending::Event::Complete(k,v),input,coin,true);
    assert(project(h.push(t.1)).drop_last() =~= project(h));
}

pub open spec fn historical<S,K>(z:Observer,h:Full,w:g::World<S,K,a::Event,g::Bytes,timed::Action<a::Command>>,st:S,coin:K)
    ->Option<(S,g::Round<Event>)>{
    match turn(z,h).0 {Some((b,t,Choice::Original(act)))=>{
        let (n,e,p)=w(st,b,act,coin);Some((n,ordinary(t,e,p)))},_=>None}
}
pub open spec fn legacy<S,K>(z:a::Observer,h:Full,w:g::World<S,K,a::Event,g::Bytes,timed::Action<a::Command>>,st:S,tape:Seq<K>)
    ->Full decreases tape.len(){
    if tape.len()==0{h}else{match historical(lift(z),h,w,st,tape[0]){
        Some((n,r))=>legacy(z,h.push(r),w,n,tape.skip(1)),None=>h}}
}
pub proof fn old_run<S,K>(z:a::Observer,h:Full,w:g::World<S,K,a::Event,g::Bytes,timed::Action<a::Command>>,st:S,tape:Seq<K>)
    ensures project(legacy(z,h,w,st,tape))==g::run(w,z.env,z.host,st,project(h),tape),
    decreases tape.len(),
{
    projects(h);
    if tape.len()>0{if let Some(cmd)=(z.env)(project(h)){
        let (n,r)=historical(lift(z),h,w,st,tape[0]).unwrap();
        assert(h.push(r).drop_last() =~= h);
        assert(project(h.push(r))==project(h).push(g::advance(w,z.host,st,project(h),cmd,tape[0]).1));
        old_run(z,h.push(r),w,n,tape.skip(1));
    }}
}
pub open spec fn gated(c:a::Config,z:a::Observer,quota:nat)->a::Observer {
    a::Observer{env:timed::environment(a::protocol(c,z),quota),..z}
}
// A public policy with a fixed marker can stop after seeing the actual returned byte.
// On a different positive short return it polls the same original ticket again.
pub open spec fn sample(z:a::Observer,k:Read,marker:u8)->Observer {
    Observer{
        env:|h:Full|{
            let stop=h.len()>0 && (h.last().public matches Event::Physical(p) && p.ticket==k &&
                (p.returned matches d::RawRow::Bytes(b) && b.len()>0 && b[0]==marker));
            (if stop{None}else{Some((seq![],seq![]))},seq![m::Op::Local])},
        host:|_,_|(Choice::Receive(k),seq![m::Op::Local]),
        vote:lift(z).vote,
    }
}
pub proof fn adaptive<S:Raw>(base:a::Observer,h:Full,before:Seq<d::Lane<S>>,after:Seq<d::Lane<S>>,
    k:Read,cut:usize,demand:usize,b:Vec<u8>,marker:u8)
    requires 0<b.len()<demand,physical(sample(base,k,marker),h,before,after,d::Observation::Raw(k,cut,demand,d::RawRow::Bytes(b))).is_some(),
    ensures ({
        let z=sample(base,k,marker);let o=d::Observation::Raw(k,cut,demand,d::RawRow::Bytes(b));
        let n=h.push(physical(z,h,before,after,o).unwrap());let t=turn(z,n);
        &&& t.0==(if b[0]==marker{None}else{Some((seq![],seq![],Choice::Receive(k)))})
        &&& t.1.len()==(if b[0]==marker{1int}else{2int})
        &&& decisions(z,n)==decisions(z,h)+turn(z,h).1
        &&& accounting(n)==accounting(h)+copies(Physical{ticket:k,cut,demand,returned:d::RawRow::Bytes(b)})
    }),
{
    let z=sample(base,k,marker);let r=physical(z,h,before,after,d::Observation::Raw(k,cut,demand,d::RawRow::Bytes(b))).unwrap();
    assert(h.push(r).drop_last() =~= h);
}
// A raw-event charge records one local operation for the row and one per byte.
// Additional observer work and any oracle queries are supplied by the reached decisions.
pub proof fn local_work(n:nat)
    ensures work::queries(Seq::new(n,|_:int|m::Op::Local))==0,decreases n,
{
    if n>0 {local_work((n-1) as nat);assert(Seq::new(n,|_:int|m::Op::Local).drop_last() =~= Seq::new((n-1) as nat,|_:int|m::Op::Local));}
}
pub proof fn priced(z:Observer,c:a::Config,h:Full,consulted_stop:bool)
    ensures ({
        let local=a::replay(c,project(h));let d=(z.vote)(h,local.saved,local.inbox);
        let prior=local.work+local.work+d.1;let added=decisions(z,h)+accounting(h)+(if consulted_stop{(z.env)(h).1}else{seq![]});
        &&& work::charge(score(c,z,h,consulted_stop).1)==work::plus(work::charge(prior),work::charge(added))
    }),
{
    let local=a::replay(c,project(h));let prior=local.work+local.work+(z.vote)(h,local.saved,local.inbox).1;
    let added=decisions(z,h)+accounting(h)+(if consulted_stop{(z.env)(h).1}else{seq![]});
    assert(score(c,z,h,consulted_stop).1 =~= prior+added);work::append(prior,added);
}
}
