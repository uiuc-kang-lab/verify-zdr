//! CPU eligibility refinement for the exact-time public notification path.
use crate::{mailbox_placement as cpu,public_notification_path as path};
use vstd::prelude::*;

verus! {
// Here the designated-core task class in mailbox_placement is the public
// notification cohort. A private job can contend for this physical core
// only when its eligible CPUs intersect the logical siblings.
pub open spec fn contender(tasks:cpu::Tasks,core:Set<nat>,runnable:Set<nat>)->bool {
    exists|i:nat| runnable.contains(i) && tasks.dom().contains(i) &&
        !(#[trigger] tasks[i]).worker && !tasks[i].cpus.disjoint(core)
}
pub proof fn excluded(tasks:cpu::Tasks,core:Set<nat>,runnable:Set<nat>)
    requires cpu::placed(core,tasks),
    ensures !contender(tasks,core,runnable),
{}

pub proof fn throughout(tasks:cpu::Tasks,core:Set<nat>,events:Seq<cpu::Event>,runnable:Set<nat>)
    requires cpu::placed(core,tasks),!cpu::run(tasks,core,events).1,
    ensures !contender(cpu::run(tasks,core,events).0,core,runnable),
{
    cpu::preserved(tasks,core,events);
    excluded(cpu::run(tasks,core,events).0,core,runnable);
}

// Direct cache allocations are local to the hardware sharing domain.
// External operations include coherence, remote prefetch or eviction,
// kernel activity and any effect not covered by this locality premise.
pub enum CacheEvent<X> {
    Private {task:nat, cpu:nat, op:X},
    External(X),
}
pub struct CacheRow<X> {pub tasks:cpu::Tasks, pub event:CacheEvent<X>}
pub open spec fn eligible_row<X>(r:CacheRow<X>,core:Set<nat>)->bool {
    match r.event {
        CacheEvent::Private{task,cpu:at,..}=>cpu::placed(core,r.tasks)
            && r.tasks.dom().contains(task) && !r.tasks[task].worker
            && r.tasks[task].cpus.contains(at),
        CacheEvent::External(_)=>true,
    }
}
pub open spec fn cache_prefix<S,X>(initial:S,domain:Set<nat>,rows:Seq<CacheRow<X>>,
    transition:spec_fn(S,X)->S,include_private:bool)->S decreases rows.len() {
    if rows.len()==0 {initial} else {
        let prior=cache_prefix(initial,domain,rows.drop_last(),transition,include_private);
        match rows.last().event {
            CacheEvent::Private{cpu:at,op,..}=>if include_private && domain.contains(at) {
                transition(prior,op)
            } else {prior},
            CacheEvent::External(op)=>transition(prior,op),
        }
    }
}
pub proof fn local_cache_prefix<S,X>(initial:S,domain:Set<nat>,core:Set<nat>,
    rows:Seq<CacheRow<X>>,transition:spec_fn(S,X)->S)
    requires domain.subset_of(core),
        forall|i:int| 0<=i<rows.len() ==> eligible_row(#[trigger] rows[i],core),
    ensures cache_prefix(initial,domain,rows,transition,true)
        ==cache_prefix(initial,domain,rows,transition,false),
    decreases rows.len(),
{
    if rows.len()>0 {
        let prefix=rows.drop_last();
        assert forall|i:int| 0<=i<prefix.len() implies eligible_row(#[trigger] prefix[i],core) by {
            assert(prefix[i]==rows[i]);
        }
        local_cache_prefix(initial,domain,core,prefix,transition);
        let r=rows.last();
        assert(eligible_row(r,core));
        match r.event {
            CacheEvent::Private{task,cpu:at,..}=>{
                assert(cpu::fits(core,r.tasks[task]));
                assert(!domain.contains(at));
            },
            _=>{},
        }
    }
}

// Physical byte ranges use mathematical endpoints, including for a store
// ending at the top of address space. Zero-width operations touch no line.
pub open spec fn touches_line(addr:nat,width:nat,base:nat)->bool {
    exists|b:nat| addr<=b<addr+width && #[trigger] (b/64)==base/64
}
pub proof fn separate_store(base:nat,addr:nat,width:nat)
    requires base%64==0, addr+width<=base || base+64<=addr,
    ensures !touches_line(addr,width,base),
{
    assert forall|b:nat| addr<=b<addr+width implies (#[trigger] (b/64))!=base/64 by {
        assert(b==64*(b/64)+b%64);
        assert(base==64*(base/64)+base%64);
    }
}

// Keep every latch access and every other effect, including coherence
// traffic caused by an access to the latch itself. Removing direct
// same-line updates from disjoint live allocations preserves line state.
pub enum LineEvent<X> { OtherStore {addr:nat,width:nat,op:X}, Retained(X) }
pub open spec fn apply_line<S,X>(s:S,base:nat,event:LineEvent<X>,
    change:spec_fn(S,X)->S,charge_stores:bool)->S {
    match event {
        LineEvent::OtherStore{addr,width,op}=>if charge_stores && touches_line(addr,width,base) {
            change(s,op)
        } else {s},
        LineEvent::Retained(op)=>change(s,op),
    }
}
pub open spec fn line_prefix<S,X>(s:S,base:nat,rows:Seq<LineEvent<X>>,
    change:spec_fn(S,X)->S,charge_stores:bool)->S decreases rows.len() {
    if rows.len()==0 {s} else {
        let p=line_prefix(s,base,rows.drop_last(),change,charge_stores);
        apply_line(p,base,rows.last(),change,charge_stores)
    }
}
pub open spec fn disjoint_store<X>(e:LineEvent<X>,base:nat)->bool {
    match e {
        LineEvent::OtherStore{addr,width,..}=>addr+width<=base || base+64<=addr,
        _=>true,
    }
}
pub proof fn isolated_line<S,X>(s:S,base:nat,rows:Seq<LineEvent<X>>,change:spec_fn(S,X)->S)
    requires base%64==0, forall|i:int| 0<=i<rows.len() ==> disjoint_store(#[trigger] rows[i],base),
    ensures line_prefix(s,base,rows,change,true)==line_prefix(s,base,rows,change,false),
    decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.drop_last();
        assert forall|i:int| 0<=i<p.len() implies disjoint_store(#[trigger] p[i],base) by {
            assert(p[i]==rows[i]);
        }
        isolated_line(s,base,p,change);
        assert(disjoint_store(rows.last(),base));
        match rows.last() {
            LineEvent::OtherStore{addr,width,..}=>separate_store(base,addr,width),
            _=>{},
        }
    }
}

// An internal reduction of *one physical arm*. Private state and tape stay
// within that arm. The timed action (including an observed store), the
// queue transition, and every other physical effect remain in the driver.
pub type LineBackend<P,S,X,A,C,K> =
    spec_fn(P,S,path::State,A,C)->(P,LineEvent<X>,path::Action<K>);
pub open spec fn line_driver<P,S,X,A,C,K>(backend:LineBackend<P,S,X,A,C,K>,base:nat,
    change:spec_fn(S,X)->S,charge_stores:bool)->path::Driver<(P,S),A,C,K> {
    |state:(P,S),s:path::State,a:A,c:C| {
        let (p,line)=state;
        let (p1,event,action)=backend(p,line,s,a,c);
        ((p1,apply_line(line,base,event,change,charge_stores)),action)
    }
}
pub proof fn stopped_line<P,S,X,A,C,K,O>(p:P,line:S,s:path::State,h:Seq<O>,coins:Seq<C>,
    host:path::Host<O,A>,obs:path::Observe<K,O>,backend:LineBackend<P,S,X,A,C,K>,base:nat,
    change:spec_fn(S,X)->S,valid:spec_fn(P,S)->bool)
    requires base%64==0, valid(p,line),
        forall|p:P,x:S,s:path::State,a:A,c:C| valid(p,x) ==> ({
            let (p1,event,action)=#[trigger] backend(p,x,s,a,c);
            disjoint_store(event,base) && valid(p1,apply_line(x,base,event,change,false))
        }),
    ensures path::run(s,(p,line),h,coins,host,line_driver(backend,base,change,true),obs)
         == path::run(s,(p,line),h,coins,host,line_driver(backend,base,change,false),obs),
    decreases coins.len(),
{
    if coins.len()>0 && host(h).is_some() {
        let a=host(h).unwrap();
        let (p1,event,e)=backend(p,line,s,a,coins[0]);
        assert(disjoint_store(event,base));
        match event {
            LineEvent::OtherStore{addr,width,..}=>separate_store(base,addr,width),
            _=>{},
        }
        let next=apply_line(line,base,event,change,false);
        let ns=path::step(s,e.op);
        stopped_line(p1,next,ns,h.push(obs(s,e,ns)),coins.skip(1),host,obs,backend,base,change,valid);
    }
}

pub type Local<Q,A,C,K>=spec_fn(Q,path::State,A,C,bool)->(Q,path::Action<K>);
pub type Private<P,A,C>=spec_fn(P,path::State,A,C)->P;
pub open spec fn physical<P,Q,A,C,K>(next:Private<P,A,C>,local:Local<Q,A,C,K>,
    tasks:spec_fn(P)->cpu::Tasks,runnable:spec_fn(P)->Set<nat>,core:Set<nat>)
    ->path::Driver<(P,Q),A,C,K> {
    |state:(P,Q),s:path::State,a:A,c:C| {
        let (p,q)=state;
        let (q1,e)=local(q,s,a,c,contender(tasks(p),core,runnable(p)));
        ((next(p,s,a,c),q1),e)
    }
}
pub open spec fn public_driver<Q,A,C,K>(local:Local<Q,A,C,K>)->path::Driver<Q,A,C,K> {
    |q:Q,s:path::State,a:A,c:C| local(q,s,a,c,false)
}

// The retained public driver includes the timed queue and clock results.
// The only private input to 'local' here is direct scheduler contention.
// Cache, memory, interrupts and other effects must have a common public
// law or be separately charged in the application; affinity cannot imply it.
pub proof fn stopped<P,Q,A,C,K,O>(p:P,q:Q,s:path::State,h:Seq<O>,coins:Seq<C>,
    host:path::Host<O,A>,obs:path::Observe<K,O>,next:Private<P,A,C>,local:Local<Q,A,C,K>,
    tasks:spec_fn(P)->cpu::Tasks,runnable:spec_fn(P)->Set<nat>,core:Set<nat>)
    requires cpu::placed(core,tasks(p)),
        forall|p:P,s:path::State,a:A,c:C| cpu::placed(core,tasks(p)) ==>
            cpu::placed(core,tasks(#[trigger] next(p,s,a,c))),
    ensures path::run(s,(p,q),h,coins,host,physical(next,local,tasks,runnable,core),obs)
        ==path::run(s,q,h,coins,host,public_driver(local),obs),
    decreases coins.len(),
{
    if coins.len()>0 && host(h).is_some() {
        excluded(tasks(p),core,runnable(p));
        let a=host(h).unwrap();let c=coins[0];let p1=next(p,s,a,c);
        let (q1,e)=local(q,s,a,c,false);
        let ns=path::step(s,e.op);
        stopped(p1,q1,ns,h.push(obs(s,e,ns)),coins.skip(1),host,obs,next,local,tasks,runnable,core);
    }
}
// A mask may change temporarily. Count a competing private task only
// when it is runnable, eligible on this core, and changes a reached public
// transition. Explicitly carry any persistent resource state in Q.
pub open spec fn affected<P,Q,A,C,K,O>(p:P,q:Q,s:path::State,h:Seq<O>,coins:Seq<C>,
    host:path::Host<O,A>,obs:path::Observe<K,O>,next:Private<P,A,C>,local:Local<Q,A,C,K>,
    tasks:spec_fn(P)->cpu::Tasks,runnable:spec_fn(P)->Set<nat>,core:Set<nat>)->bool
    decreases coins.len(),
{
    if coins.len()==0 || host(h).is_none() {false} else {
        let a=host(h).unwrap();let c=coins[0];
        let busy=contender(tasks(p),core,runnable(p));
        let (q1,e)=local(q,s,a,c,false);let ns=path::step(s,e.op);
        (busy && local(q,s,a,c,true)!=(q1,e)) ||
            affected(next(p,s,a,c),q1,ns,h.push(obs(s,e,ns)),coins.skip(1),host,obs,next,local,tasks,runnable,core)
    }
}

pub proof fn insensitive_prefix<P,Q,A,C,K,O>(p:P,q:Q,s:path::State,h:Seq<O>,coins:Seq<C>,
    host:path::Host<O,A>,obs:path::Observe<K,O>,next:Private<P,A,C>,local:Local<Q,A,C,K>,
    tasks:spec_fn(P)->cpu::Tasks,runnable:spec_fn(P)->Set<nat>,core:Set<nat>)
    requires !affected(p,q,s,h,coins,host,obs,next,local,tasks,runnable,core),
    ensures path::run(s,(p,q),h,coins,host,physical(next,local,tasks,runnable,core),obs)
        ==path::run(s,q,h,coins,host,public_driver(local),obs),
    decreases coins.len(),
{
    if coins.len()>0 && host(h).is_some() {
        let a=host(h).unwrap();let c=coins[0];let (q1,e)=local(q,s,a,c,false);
        let ns=path::step(s,e.op);
        insensitive_prefix(next(p,s,a,c),q1,ns,h.push(obs(s,e,ns)),coins.skip(1),
                           host,obs,next,local,tasks,runnable,core);
    }
}

pub struct Case<P,Q,C,O> { pub p:P,pub q:Q,pub s:path::State,pub h:Seq<O>,pub coins:Seq<C> }
pub type PathLaw<P,Q,A,C,K,O>=(path::Host<O,A>,path::Observe<K,O>,Private<P,A,C>,Local<Q,A,C,K>,
    spec_fn(P)->cpu::Tasks,spec_fn(P)->Set<nat>,Set<nat>);
pub open spec fn hit<P,Q,A,C,K,O>(c:Case<P,Q,C,O>,d:PathLaw<P,Q,A,C,K,O>)->bool {
    affected(c.p,c.q,c.s,c.h,c.coins,d.0,d.1,d.2,d.3,d.4,d.5,d.6)
}
pub open spec fn history<P,Q,A,C,K,O>(c:Case<P,Q,C,O>,d:PathLaw<P,Q,A,C,K,O>,actual:bool)->Seq<O> {
    if actual {path::run(c.s,(c.p,c.q),c.h,c.coins,d.0,physical(d.2,d.3,d.4,d.5,d.6),d.1)}
    else {path::run(c.s,c.q,c.h,c.coins,d.0,public_driver(d.3),d.1)}
}

// 'other' is the residual coupling failure. On its complement both actual
// stopped histories reduce to these drivers, with original marginals.
// Arbitrary correlation between residual failures and contention is allowed.
pub proof fn application_charge<P,Q,A,C,K,O>(n:nat,rows:spec_fn(nat)->Case<P,Q,C,O>,d:PathLaw<P,Q,A,C,K,O>,
    l:spec_fn(nat)->Seq<O>,r:spec_fn(nat)->Seq<O>,other:spec_fn(nat)->bool,test:spec_fn(Seq<O>)->bool)
    requires forall|i:nat| !#[trigger] other(i) ==> l(i)==history(rows(i),d,true) && r(i)==history(rows(i),d,false),
    ensures ({
        let loss=crate::release_jitter::line(0,n,|i:nat| other(i)||hit(rows(i),d));
        let left=crate::release_jitter::line(0,n,|i:nat| test(l(i)));
        let right=crate::release_jitter::line(0,n,|i:nat| test(r(i)));
        &&& left<=right+loss && right<=left+loss
    }),
{
    let yes=|i:nat| test(l(i));let no=|i:nat| test(r(i));
    assert forall|i:nat| (#[trigger] yes(i))!=no(i) implies other(i)||hit(rows(i),d) by {
        if !other(i) && !hit(rows(i),d) {
            let c=rows(i);
            insensitive_prefix(c.p,c.q,c.s,c.h,c.coins,d.0,d.1,d.2,d.3,d.4,d.5,d.6);
        }
    }
    crate::release_jitter::line_residual(0,n,yes,no,|i:nat| other(i)||hit(rows(i),d));
}

}
