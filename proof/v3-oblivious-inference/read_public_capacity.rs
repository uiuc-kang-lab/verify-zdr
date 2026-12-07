//! A causal upper bound on the byte positions to consume at each public read.
use crate::{read_slack_forecast as slack, read_progress_forecast as r, progress_forecast as t,
    progress_forecast_game as game, isolated_counts as count, isolated_qwen as app,
    isolated_application as core, isolated_stream as st, joint as j, read_risk as risk};
use vstd::prelude::*;

verus! {
pub type Rule<B,A,O> = spec_fn(B,r::Key<A,O>)->(B,nat);
pub type Path<A,O> = t::History<r::Key<A,O>,nat>;

pub open spec fn key<A,O>(q:r::Key<A,O>,cap:nat)->r::Key<A,O> {
    let (a,(o,read,cut,present))=q;
    (a,(o,match read {Some((n,tick))=>Some((count::min(n,cap),tick)),None=>None},cut,present))
}
pub open spec fn narrow<B,A,O>(rule:Rule<B,A,O>,state:B,v:Path<A,O>)->Path<A,O>
    decreases v.len(),
{
    if v.len()==0 {seq![]} else {
        let (q,next)=v.first();let (b,n)=rule(state,q);
        seq![(key(q,n),next)]+narrow(rule,b,v.drop_first())
    }
}
pub open spec fn covered<B,A,O>(rule:Rule<B,A,O>,b:B,v:Path<A,O>,low:nat)->bool
    decreases v.len(),
{
    v.len()==0 || ({
        let (q,next)=v.first();let (b1,n)=rule(b,q);
        next<=low+n && covered(rule,b1,v.drop_first(),next)
    })
}
pub proof fn legal<B,A,O>(rule:Rule<B,A,O>,b:B,v:Path<A,O>,low:nat)
    requires r::facts(v,low),covered(rule,b,v,low),
    ensures r::facts(narrow(rule,b,v),low),
    decreases v.len(),
{
    if v.len()>0 {
        let (q,next)=v.first();let (b1,n)=rule(b,q);
        let z=narrow(rule,b,v);
        assert(z.drop_first() =~= narrow(rule,b1,v.drop_first()));
        legal(rule,b1,v.drop_first(),next);
    }
}
pub open spec fn propose<N,B,A,V,D>(p:j::Propose<N,A,V,D>)->j::Propose<(N,B,slack::Deck),A,V,D> {
    |s:(N,B,slack::Deck),a:A,c:V|p(s.0,a,c)
}
pub open spec fn publish<N,B,A,D,L,V,O>(base:j::Publish<N,A,D,L,V,r::Residual<O>>,rule:Rule<B,A,O>)
    ->j::Publish<(N,B,slack::Deck),A,D,L,V,r::Row<O>> {
    |s:(N,B,slack::Deck),a:A,d:D,l:L,c:V|{
        let (ms,row)=base(s.0,a,d,l,c);let q=(a,row);let (b,cap)=rule(s.1,q);
        let (deck,got)=slack::draw(s.2,slack::width(key(q,cap)));
        ((ms,b,deck),(got,row))
    }
}
pub proof fn replay<S,C,A,O,F,N,V,K,D,L,B>(w:j::World<S,C,r::Row<O>,st::Request,A>,
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,base:j::Publish<N,A,D,L,V,r::Residual<O>>,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,s:S,fs:F,ms:N,h:j::History<r::Row<O>>,
    rule:Rule<B,A,O>,b:B,low:nat,deck:slack::Deck,lc:Seq<C>,rc:Seq<(K,V)>)
    requires game::residual(w,j::ideal(p,fun,base),env,host,s,(fs,ms),h,lc,rc),
        slack::follows(deck,narrow(rule,b,game::path(w,env,host,s,h,low,lc)),low),
    ensures j::run(w,env,host,s,h,lc)==j::run(j::ideal(propose(p),fun,publish(base,rule)),env,host,(fs,(ms,b,deck)),h,rc),
    decreases lc.len(),
{
    if lc.len()>0 && rc.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);
        let (next,row)=j::advance(w,host,s,h,cmd,lc[0]);
        let z=j::ideal(p,fun,base)((fs,ms),cmd.0,a,rc[0]).0;
        let more=h.push(row);let n=low+row.public.0;let q=(a,row.public.1);let (b1,cap)=rule(b,q);
        let v=game::path(w,env,host,s,h,low,lc);
        assert(v.drop_first() =~= game::path(w,env,host,next,more,n,lc.skip(1)));
        assert(narrow(rule,b,v).drop_first() =~= narrow(rule,b1,v.drop_first()));
        replay(w,p,fun,base,env,host,next,z.0,z.1,more,rule,b1,n,slack::draw(deck,slack::width(key(q,cap))).0,lc.skip(1),rc.skip(1));
    }
}
pub proof fn application<M,A,T,O,F,N,V,K,D,L,B>(weights:Seq<f32>,plan:risk::ClockPlan<M,A,T,O>,
    effect:risk::Effect<M,A,bool,T>,encode:count::Packet<bool>,done:core::Finish<bool>,addr:j::Address,
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,base:j::Publish<N,A,D,L,V,r::Residual<O>>,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,s:risk::Left<M>,fs:F,ms:N,
    rule:Rule<B,A,O>,b:B,lc:Seq<(bool,T)>,rc:Seq<(K,V)>)
    requires r::accounted(s,0),
        covered(rule,b,game::path(r::world(app::actual(weights,plan,effect,encode,done,addr)),env,host,s,seq![],0,lc),0),
        game::residual(r::world(app::actual(weights,plan,effect,encode,done,addr)),j::ideal(p,fun,base),
            env,host,s,(fs,ms),seq![],lc,rc),
    ensures ({
        let w=r::world(app::actual(weights,plan,effect,encode,done,addr));
        exists|deck:slack::Deck| deck.yes<=16 && deck.ticket<t::ways(deck.yes,deck.no) &&
            j::run(w,env,host,s,seq![],lc)==
            j::run(j::ideal(propose(p),fun,publish(base,rule)),env,host,(fs,(ms,b,deck)),seq![],rc)
    }),
{
    let w=r::world(app::actual(weights,plan,effect,encode,done,addr));let v=game::path(w,env,host,s,seq![],0,lc);
    r::cutoff_counts(weights,plan,effect,encode,done,addr,env,host,s,seq![],0,lc);
    legal(rule,b,v,0);let z=narrow(rule,b,v);slack::universal_match(z,0);
    let deck=choose|deck:slack::Deck| #[trigger] slack::valid_match(z,0,deck);
    replay(w,p,fun,base,env,host,s,fs,ms,seq![],rule,b,0,deck,lc,rc);
}

pub enum Mark { Offer, Close, Keep }
pub enum Phase { Waiting, Active, Closed }
pub open spec fn phase<X>(s:count::State<X>)->Phase {
    match s {count::State::Waiting=>Phase::Waiting,count::State::Body(_)=>Phase::Active,count::State::Closed=>Phase::Closed}
}
pub open spec fn mark(io:count::Io)->Mark {
    match io {count::Io::Offer=>Mark::Offer,count::Io::Close=>Mark::Close,_=>Mark::Keep}
}
pub open spec fn update(s:Phase,m:Mark)->Phase {
    match m {Mark::Close=>Phase::Closed,Mark::Offer if s==Phase::Waiting=>Phase::Active,_=>s}
}
pub open spec fn body_rule<A,O>(decode:spec_fn(A,O)->Mark)->Rule<Phase,A,O> {
    |s:Phase,q:r::Key<A,O>| (update(s,decode(q.0,q.1.0)),if s==Phase::Active {16nat} else {0nat})
}
// Only this projection of the modeled operation needs to be recoverable.
// Neither the grant nor the post-perturbation read tick is an input here.
pub open spec fn visible<M,A,T,O>(plan:risk::ClockPlan<M,A,T,O>,decode:spec_fn(A,O)->Mark)->bool {
    forall|m:M,bit:Option<bool>,a:A,c:T| {
        let e=(#[trigger] plan(m,bit,a,c)).1;
        decode(a,e.observation.0.0)==mark(e.observation.1)
    }
}
pub proof fn body_coverage<M,A,T,O>(weights:Seq<f32>,plan:risk::ClockPlan<M,A,T,O>,
    effect:risk::Effect<M,A,bool,T>,encode:count::Packet<bool>,done:core::Finish<bool>,addr:j::Address,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,s:risk::Left<M>,h:j::History<r::Row<O>>,
    low:nat,coins:Seq<(bool,T)>,decode:spec_fn(A,O)->Mark)
    requires visible(plan,decode),r::accounted(s,low),
    ensures covered(body_rule(decode),phase(s.0.machine.1),
        game::path(r::world(app::actual(weights,plan,effect,encode,done,addr)),env,host,s,h,low,coins),low),
    decreases coins.len(),
{
    if coins.len()>0 && env(h).is_some() {
        let w=r::world(app::actual(weights,plan,effect,encode,done,addr));
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);let c=coins[0];
        let (next,row)=j::advance(w,host,s,h,cmd,c);
        let alt=risk::perturbed(plan,effect,s.0,cmd.0.0,c);
        let io=alt(s.0.machine.0,s.0.latch,a,c.1).1.observation.1;
        let original=plan(s.0.machine.0,s.0.latch,a,c.1).1;
        assert(mark(io)==mark(original.observation.1));
        count::count_step(s.0.machine.1,io,encode(s.0.worker,cmd.0.0,c.0));
        count::budget_step(count::remaining(s.0.machine.1),io,(16-low) as nat);
        let got=row.public.0;let v=game::path(w,env,host,s,h,low,coins);
        assert(v.drop_first() =~= game::path(w,env,host,next,h.push(row),low+got,coins.skip(1)));
        assert(phase(next.0.machine.1)==update(phase(s.0.machine.1),mark(io)));
        assert(r::accounted(next,low+got));
        body_coverage(weights,plan,effect,encode,done,addr,env,host,next,h.push(row),low+got,coins.skip(1),decode);
    }
}

// A one-time independent choice can keep the unrestricted predictor in the
// mixture even if a proposed public classifier occasionally misses a read.
pub open spec fn select<B,A,O>(rule:Rule<B,A,O>,use_cap:bool)->Rule<B,A,O> {
    |b:B,q:r::Key<A,O>| {let (next,n)=rule(b,q);(next,if use_cap {n} else {16nat})}
}
pub proof fn fallback<B,A,O>(rule:Rule<B,A,O>,b:B,v:Path<A,O>,low:nat)
    requires r::facts(v,low),
    ensures covered(select(rule,false),b,v,low),
    decreases v.len(),
{
    if v.len()>0 {
        let (q,next)=v.first();fallback(rule,rule(b,q).0,v.drop_first(),next);
    }
}

// A public predecessor may arrive early. After it the window stays open.
pub open spec fn after_cue<A,O>(cue:spec_fn(A,O)->bool)->Rule<bool,A,O> {
    |opened:bool,q:r::Key<A,O>| {
        let possible=opened || cue(q.0,q.1.0);
        (possible,if possible {16nat} else {0nat})
    }
}
pub open spec fn preceded<M,A,T,O>(plan:risk::ClockPlan<M,A,T,O>,cue:spec_fn(A,O)->bool)->bool {
    forall|m:M,bit:Option<bool>,a:A,c:T| {
        let e=(#[trigger] plan(m,bit,a,c)).1;
        e.observation.1==count::Io::Offer ==> cue(a,e.observation.0.0)
    }
}
// On an offer row the public flag may reflect an earlier accepted grant.
// It can be true for arbitrary other operations, including before the offer.
pub proof fn precursor_coverage<M,A,T,O>(weights:Seq<f32>,plan:risk::ClockPlan<M,A,T,O>,
    effect:risk::Effect<M,A,bool,T>,encode:count::Packet<bool>,done:core::Finish<bool>,addr:j::Address,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,s:risk::Left<M>,h:j::History<r::Row<O>>,
    low:nat,coins:Seq<(bool,T)>,cue:spec_fn(A,O)->bool,opened:bool)
    requires preceded(plan,cue),r::accounted(s,low),phase(s.0.machine.1)==Phase::Active ==> opened,
    ensures covered(after_cue(cue),opened,
        game::path(r::world(app::actual(weights,plan,effect,encode,done,addr)),env,host,s,h,low,coins),low),
    decreases coins.len(),
{
    if coins.len()>0 && env(h).is_some() {
        let w=r::world(app::actual(weights,plan,effect,encode,done,addr));
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);let c=coins[0];
        let (next,row)=j::advance(w,host,s,h,cmd,c);
        let alt=risk::perturbed(plan,effect,s.0,cmd.0.0,c);
        let io=alt(s.0.machine.0,s.0.latch,a,c.1).1.observation.1;
        let source=plan(s.0.machine.0,s.0.latch,a,c.1).1;
        assert(mark(io)==mark(source.observation.1));
        let possible=opened || cue(a,row.public.1.0);
        count::count_step(s.0.machine.1,io,encode(s.0.worker,cmd.0.0,c.0));
        count::budget_step(count::remaining(s.0.machine.1),io,(16-low) as nat);
        let got=row.public.0;let v=game::path(w,env,host,s,h,low,coins);
        assert(v.drop_first() =~= game::path(w,env,host,next,h.push(row),low+got,coins.skip(1)));
        assert(phase(next.0.machine.1)==Phase::Active ==> possible);
        assert(r::accounted(next,low+got));
        precursor_coverage(weights,plan,effect,encode,done,addr,env,host,next,h.push(row),low+got,coins.skip(1),cue,possible);
    }
}
}
