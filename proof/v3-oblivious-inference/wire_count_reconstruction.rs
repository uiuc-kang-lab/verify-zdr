//! Reconstruct guest and then host counts from a count-free wire experiment.
use super::*;
use crate::{retirement_budget as budget,retired_epoch as ep,host_counter_prefix as family};
use vstd::prelude::*;
#[path="joint_isa_grants.rs"]
pub mod joint_isa;
#[path="joined_count_reconstruction.rs"]
pub mod joined_counts;
verus! {
// Receipt issuance and the ready/receive flags belong to the base protocol.
// Neither a retired count nor a receipt's numeric stamp is a protocol field.
pub struct Released<G> {
    pub fragments:Seq<(G,Seq<u8>)>,pub ready:Option<bool>,pub receive:Option<bool>,pub issued:bool,
}
pub open spec fn bare<G>(p:Released<G>)->Wire<G> {
    Wire{fragments:p.fragments,guest:((0,p.ready,p.receive),if p.issued {Some(0)} else {None})}
}
pub open spec fn strip<G>(p:Wire<G>)->Released<G> {
    Released{fragments:p.fragments,ready:p.guest.0.1,receive:p.guest.0.2,issued:p.guest.1.is_some()}
}
pub open spec fn protocol<S,C,U,A,G>(w:j::World<S,C,Released<G>,U,A>)->j::World<S,C,Wire<G>,U,A> {
    |s:S,u:U,a:A,c:C| {let r=w(s,u,a,c);(r.0,bare(r.1),r.2)}
}
pub type Guest<D,A,G>=spec_fn(D,A,Released<G>)->(D,nat);
pub open spec fn guest_step<D,A,G>(guest:Guest<D,A,G>)->Step<D,A,G> {
    |s:D,a:A,p:Wire<G>|guest(s,a,strip(p))
}
pub open spec fn both<D,H,A,G>(guest:Guest<D,A,G>,host:Step<H,A,G>)->Step<(Ledger<D>,H),A,G> {
    |s:(Ledger<D>,H),a:A,p:Wire<G>| {
        let next=account(guest_step(guest),s.0,a,p);
        let outside=host(s.1,a,next.1);
        ((next.0,outside.0),((next.0.work-s.0.work) as nat)+outside.1)
    }
}
pub open spec fn merge<D,H>(guest:Ledger<D>,host:Ledger<H>)->Ledger<(Ledger<D>,H)> {
    Ledger{local:(guest,host.local),work:guest.work+host.work}
}
pub proof fn round<D,H,A,G>(g:Guest<D,A,G>,h:Step<H,A,G>,x:Ledger<D>,y:Ledger<H>,a:A,p:Released<G>)
    ensures ({
        let u=account(guest_step(g),x,a,bare(p));let v=account(h,y,a,u.1);
        let joined=account(both(g,h),merge(x,y),a,bare(p));
        &&& joined==(merge(u.0,v.0),v.1)
        &&& joined.1.guest.0.0==u.0.work+v.0.work
        &&& joined.1.guest.1==if p.issued {Some(u.0.work+v.0.work)} else {None}
        &&& strip(joined.1)==p
    }),
{}
// The host sees only the fragments and metadata released by this round,
// and may use its reconstructed guest view when charging local instructions.
pub proof fn reduction<S,C,U,A,D,H,G>(w:j::World<S,C,Released<G>,U,A>,
    g:Guest<D,A,G>,h:Step<H,A,G>,x:Ledger<D>,y:Ledger<H>,
    host:j::Host<Wire<G>,A>,env:j::Env<Wire<G>,U>,test:j::Test<Wire<G>>,law:prob::Law<(S,Seq<C>)>)
    ensures ({
        let step=both(g,h);let state=merge(x,y);let raw=protocol(w);
        prob::expectation(law,|z:(S,Seq<C>)|if test(j::run(metered(raw,step),env,host,(z.0,state),seq![],z.1)) {1} else {0})
        ==prob::expectation(law,|z:(S,Seq<C>)|if test(converted(step,state,host,j::run(raw,
            pull_env(step,state,host,env),pull_host(step,state,host),z.0,seq![],z.1))) {1} else {0})
    }),
{votes(protocol(w),both(g,h),merge(x,y),host,env,test,law);}

// The physical increment may depend on hidden machine state, the submitted
// request and hidden coins. Compare it to the public accountant only where
// this particular adaptive execution actually goes.
pub type Actual<S,U,A,C>=spec_fn(S,U,A,C)->nat;
pub open spec fn physical_world<S,C,U,A,G>(w:j::World<S,C,Released<G>,U,A>,inc:Actual<S,U,A,C>)
    ->j::World<(S,nat),C,Wire<G>,U,A> {
    |s:(S,nat),u:U,a:A,c:C| {
        let r=w(s.0,u,a,c);let n=s.1+inc(s.0,u,a,c);let p=r.1;
        ((r.0,n),Wire{fragments:p.fragments,guest:((n,p.ready,p.receive),if p.issued {Some(n)} else {None})},r.2)
    }
}
pub open spec fn reached<S,C,U,A,L,G>(w:j::World<S,C,Released<G>,U,A>,inc:Actual<S,U,A,C>,step:Step<L,A,G>,
    env:j::Env<Wire<G>,U>,host:j::Host<Wire<G>,A>,s:S,l:Ledger<L>,h:j::History<Wire<G>>,t:Seq<C>)->bool
    decreases t.len(),
{
    if t.len()==0 || env(h).is_none() {true} else {
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);let p=w(s,cmd.0,a,t[0]).1;
        let next=j::advance(metered(protocol(w),step),host,(s,l),h,cmd,t[0]);
        &&& inc(s,cmd.0,a,t[0])==step(l.local,a,bare(p)).1
        &&& reached(w,inc,step,env,host,next.0.0,next.0.1,h.push(next.1),t.skip(1))
    }
}
pub proof fn realize<S,C,U,A,L,G>(w:j::World<S,C,Released<G>,U,A>,inc:Actual<S,U,A,C>,step:Step<L,A,G>,
    env:j::Env<Wire<G>,U>,host:j::Host<Wire<G>,A>,s:S,l:Ledger<L>,h:j::History<Wire<G>>,t:Seq<C>)
    requires reached(w,inc,step,env,host,s,l,h,t),
    ensures j::run(physical_world(w,inc),env,host,(s,l.work),h,t)==
        j::run(metered(protocol(w),step),env,host,(s,l),h,t),
    decreases t.len(),
{
    if t.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();let next=j::advance(metered(protocol(w),step),host,(s,l),h,cmd,t[0]);
        let measured=j::advance(physical_world(w,inc),host,(s,l.work),h,cmd,t[0]);
        assert(next.1==measured.1);
        realize(w,inc,step,env,host,next.0.0,next.0.1,h.push(next.1),t.skip(1));
    }
}

pub open spec fn score<S,C,U,A,L,G>(w:j::World<S,C,Released<G>,U,A>,inc:Actual<S,U,A,C>,step:Step<L,A,G>,
    env:j::Env<Wire<G>,U>,host:j::Host<Wire<G>,A>,test:j::Test<Wire<G>>,l:Ledger<L>,z:(S,Seq<C>))->(nat,nat,nat) {
    let raw=j::run(protocol(w),pull_env(step,l,host,env),pull_host(step,l,host),z.0,seq![],z.1);
    let observed=j::run(physical_world(w,inc),env,host,(z.0,l.work),seq![],z.1);
    (if test(observed) {1} else {0},if test(converted(step,l,host,raw)) {1} else {0},
        if reached(w,inc,step,env,host,z.0,l,seq![],z.1) {0} else {1})
}
pub proof fn loss<S,C,U,A,L,G>(w:j::World<S,C,Released<G>,U,A>,inc:Actual<S,U,A,C>,step:Step<L,A,G>,
    env:j::Env<Wire<G>,U>,host:j::Host<Wire<G>,A>,test:j::Test<Wire<G>>,l:Ledger<L>,law:prob::Law<(S,Seq<C>)>)
    ensures ({
        let f=|z|score(w,inc,step,env,host,test,l,z);
        let observed=prob::expectation(law,|z|f(z).0);let base=prob::expectation(law,|z|f(z).1);
        let failed=prob::expectation(law,|z|f(z).2);
        &&& observed<=base+failed && base<=observed+failed
    }),
{
    let f=|z|score(w,inc,step,env,host,test,l,z);
    let empty:j::History<Wire<G>>=seq![];
    assert(j::host_history(empty) =~= seq![]);
    assert(converted(step,l,host,empty) =~= empty);
    assert forall|z:(S,Seq<C>)| ({
        let v=#[trigger] f(z);v.0<=v.1+v.2 && v.1<=v.0+v.2
    }) by {
        if f(z).2==0 {
            realize(w,inc,step,env,host,z.0,l,empty,z.1);
            online(protocol(w),step,l,host,env,z.0,empty,z.1);
        }
    }
    super::super::measured::sum(law,f);
}
pub open spec fn totals<S,C,U,A,L,G>(w:j::World<S,C,Released<G>,U,A>,inc:Actual<S,U,A,C>,step:Step<L,A,G>,
    env:j::Env<Wire<G>,U>,host:j::Host<Wire<G>,A>,test:j::Test<Wire<G>>,l:Ledger<L>,law:prob::Law<(S,Seq<C>)>)->(nat,nat,nat) {
    let f=|z|score(w,inc,step,env,host,test,l,z);
    (prob::expectation(law,|z|f(z).0),prob::expectation(law,|z|f(z).1),prob::expectation(law,|z|f(z).2))
}
pub proof fn compare<S,C,T,K,U,A,L,G>(r:j::World<S,C,Released<G>,U,A>,i:j::World<T,K,Released<G>,U,A>,
    rc:Actual<S,U,A,C>,ic:Actual<T,U,A,K>,step:Step<L,A,G>,env:j::Env<Wire<G>,U>,host:j::Host<Wire<G>,A>,
    test:j::Test<Wire<G>>,l:Ledger<L>,rl:prob::Law<(S,Seq<C>)>,il:prob::Law<(T,Seq<K>)>,eps:nat)
    requires ({
        let a=totals(r,rc,step,env,host,test,l,rl);let b=totals(i,ic,step,env,host,test,l,il);
        let m=prob::weight(rl);let n=prob::weight(il);
        &&& m>0 && n>0
        &&& a.1*n<=b.1*m+eps && b.1*m<=a.1*n+eps
    }),
    ensures ({
        let a=totals(r,rc,step,env,host,test,l,rl);let b=totals(i,ic,step,env,host,test,l,il);
        let m=prob::weight(rl);let n=prob::weight(il);let bound=eps+a.2*n+b.2*m;
        &&& a.0*n<=b.0*m+bound && b.0*m<=a.0*n+bound
    }),
{
    loss(r,rc,step,env,host,test,l,rl);loss(i,ic,step,env,host,test,l,il);
    let a=totals(r,rc,step,env,host,test,l,rl);let b=totals(i,ic,step,env,host,test,l,il);
    let m=prob::weight(rl);let n=prob::weight(il);
    assert(a.0*n<=a.1*n+a.2*n && a.1*n<=a.0*n+a.2*n) by(nonlinear_arith)
        requires a.0<=a.1+a.2, a.1<=a.0+a.2;
    assert(b.0*m<=b.1*m+b.2*m && b.1*m<=b.0*m+b.2*m) by(nonlinear_arith)
        requires b.0<=b.1+b.2, b.1<=b.0+b.2;
}
// Debit the two qualified workers separately; public runtime work has its own charge.
pub struct ServiceRound {pub tokenizer:nat,pub generation:nat,pub other_guest:nat}
pub open spec fn debit(cap:(nat,nat),r:ServiceRound)->((nat,nat),nat) {
    let t=budget::allowance(r.tokenizer,cap.0);let s=budget::allowance(r.generation,cap.1);
    (((cap.0-t) as nat,(cap.1-s) as nat),t+s+r.other_guest)
}
pub open spec fn selected(t:ep::Task,role:ep::Role)->ep::Registry {
    |x:ep::Task|if x==t {role} else {ep::Role::External}
}
pub open spec fn granted(t:ep::Task,role:ep::Role,cap:nat,q:nat,r:Seq<Run>)->bool {
    budget::checked(selected(t,role),budget::decoder_roster(t),seq![cap],q,r)
}
proof fn selected_count(t:ep::Task,role:ep::Role,r:Seq<Run>)
    requires !(role is External),
    ensures ep::amount(selected(t,role),r,None)==pmu::task(t,r),
    decreases r.len(),
{if r.len()>0 {selected_count(t,role,r.drop_last());}}
pub open spec fn outside_guests(d:scope::Domains,t:ep::Task,s:ep::Task,r:Seq<Run>)->nat decreases r.len() {
    if r.len()==0 {0} else {let x=r.last();outside_guests(d,t,s,r.drop_last())+
        if x.user_mode && (x.task.domain==d.recipient || x.task.domain==d.service)
            && x.task!=t && x.task!=s {x.n} else {0}}
}
proof fn partition(d:scope::Domains,t:ep::Task,s:ep::Task,r:Seq<Run>)
    requires d.recipient!=d.service,t.domain==d.recipient,s.domain==d.service,
    ensures pmu::domain(d.recipient,r)+pmu::domain(d.service,r)==
        pmu::task(t,r)+pmu::task(s,r)+outside_guests(d,t,s,r),
    decreases r.len(),
{if r.len()>0 {partition(d,t,s,r.drop_last());}}
pub proof fn from_grants(d:scope::Domains,t:ep::Task,s:ep::Task,r:Seq<Run>,cap:(nat,nat),q:ServiceRound)
    requires scope::separated(d),t.domain==d.recipient,s.domain==d.service,
        granted(t,ep::Role::Client,cap.0,q.tokenizer,r),granted(s,ep::Role::Service,cap.1,q.generation,r),
        outside_guests(d,t,s,r)==q.other_guest,
    ensures pmu::domain(d.recipient,r)+pmu::domain(d.service,r)==debit(cap,q).1,
{
    partition(d,t,s,r);selected_count(t,ep::Role::Client,r);selected_count(s,ep::Role::Service,r);
    budget::quantum(selected(t,ep::Role::Client),budget::decoder_roster(t),seq![cap.0],q.tokenizer,r);
    budget::quantum(selected(s,ep::Role::Service),budget::decoder_roster(s),seq![cap.1],q.generation,r);
    reveal_with_fuel(budget::available,2);
}
pub proof fn physical_round<G,H,A>(d:scope::Domains,tree:scope::HostTree,reads:Seq<pmu::Reading>,runs:Seq<Run>,
    predict:spec_fn(A,Released<G>)->ServiceRound,h:Step<H,A,G>,x:Ledger<(nat,nat)>,y:Ledger<H>,a:A,p:Released<G>)
    requires scope::separated(d),pmu::measured(reads,d,tree),pmu::covered(d,tree,pmu::keys(reads),runs),
        ({
            let r=predict(a,p);
            &&& pmu::domain(d.recipient,runs)+pmu::domain(d.service,runs)==
                budget::allowance(r.tokenizer,x.local.0)+budget::allowance(r.generation,x.local.1)+r.other_guest
            &&& h(y.local,a,account(guest_step(|cap,cmd,z|debit(cap,predict(cmd,z))),x,a,bare(p)).1).1
                ==pmu::host_work(pmu::keys(reads),runs)
        }),
    ensures ({
        let g:Guest<(nat,nat),A,G>=|cap,cmd,z|debit(cap,predict(cmd,z));
        let out=account(both(g,h),merge(x,y),a,bare(p)).1;
        &&& scope::physical(d,tree,runs).is_some()
        &&& out.guest.0.0==x.work+y.work+scope::physical(d,tree,runs).unwrap()
        &&& out.guest.1==if p.issued {Some(out.guest.0.0)} else {None}
    }),
{
    let g:Guest<(nat,nat),A,G>=|cap,cmd,z|debit(cap,predict(cmd,z));
    let v=account(guest_step(g),x,a,bare(p)).1;
    round(g,h,x,y,a,p);
    physical(d,tree,reads,runs,h,y,a,v,x.work);
}
proof fn scoped_prefix(d:scope::Domains,h:scope::HostTree,r:Seq<Run>,n:nat)
    requires n<=r.len(),scope::resolved(d,h,r),
    ensures scope::physical(d,h,r.take(n as int))==Some(
        family::family_at(|t|scope::member(d,h,t)==Some(true),r,n)),
    decreases n,
{
    if n>0 {
        scoped_prefix(d,h,r,(n-1) as nat);
        assert(r.take(n as int).drop_last() =~= r.take(n-1));
        assert(r.take(n as int).last()==r[n-1]);
    }
}
// The Docker caller is an independently observed family. Preserve its live
// contribution even at cuts before a child exits.
pub proof fn detached<G,H,A>(d:scope::Domains,tree:scope::HostTree,reads:Seq<pmu::Reading>,runs:Seq<Run>,
    caller:family::Family,t:ep::Task,s:ep::Task,
    predict:spec_fn(A,Released<G>)->ServiceRound,h:Step<H,A,G>,x:Ledger<(nat,nat)>,y:Ledger<H>,a:A,p:Released<G>)
    requires scope::separated(d),pmu::measured(reads,d,tree),pmu::covered(d,tree,pmu::keys(reads),runs),
        forall|task:ep::Task| #[trigger] caller(task) ==> task.domain==d.host && scope::member(d,tree,task)==Some(false),
        t.domain==d.recipient,s.domain==d.service,
        ({
            let q=predict(a,p);
            &&& granted(t,ep::Role::Client,x.local.0,q.tokenizer,runs)
            &&& granted(s,ep::Role::Service,x.local.1,q.generation,runs)
            &&& q.other_guest==outside_guests(d,t,s,runs)
            &&& h(y.local,a,account(guest_step(|cap,cmd,z|debit(cap,predict(cmd,z))),x,a,bare(p)).1).1
                 ==pmu::host_work(pmu::keys(reads),runs)+family::family_at(caller,runs,runs.len())
        }),
    ensures ({
        let g:Guest<(nat,nat),A,G>=|cap,cmd,z|debit(cap,predict(cmd,z));
        let out=account(both(g,h),merge(x,y),a,bare(p)).1;
        let all=|task:ep::Task|scope::member(d,tree,task)==Some(true)||caller(task);
        &&& out.guest.0.0==x.work+y.work+family::family_at(all,runs,runs.len())
        &&& out.guest.1==if p.issued {Some(out.guest.0.0)} else {None}
    }),
{
    let g:Guest<(nat,nat),A,G>=|cap,cmd,z|debit(cap,predict(cmd,z));
    let in_scope=|task:ep::Task|scope::member(d,tree,task)==Some(true);
    from_grants(d,t,s,runs,x.local,predict(a,p));round(g,h,x,y,a,p);
    pmu::partition(d,tree,reads,runs);
    assert(runs.take(runs.len() as int) =~= runs);
    scoped_prefix(d,tree,runs,runs.len());
    assert forall|task:ep::Task| !(#[trigger] in_scope(task) && caller(task)) by {}
    family::union_at(in_scope,caller,runs,runs.len());
    let all=|task:ep::Task|scope::member(d,tree,task)==Some(true)||caller(task);
    assert(all =~= (|task:ep::Task|in_scope(task)||caller(task)));
    let u=account(guest_step(g),x,a,bare(p));
    let host_work=h(y.local,a,u.1).1;
    assert(u.0.work==x.work+pmu::domain(d.recipient,runs)+pmu::domain(d.service,runs));
    assert(host_work==pmu::host_work(pmu::keys(reads),runs)+family::family_at(caller,runs,runs.len()));
    assert(family::family_at(in_scope,runs,runs.len())==scope::physical(d,tree,runs).unwrap());
}
}
