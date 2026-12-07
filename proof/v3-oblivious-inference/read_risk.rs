//! Conditional first-discrepancy budgets for adaptive public reads.
use crate::{isolated_application as app,isolated_counts as counts,isolated_stream as st,joint as j};
use vstd::prelude::*;
verus! {
// A finite joint tape law, factored by prefix. Branch indices are never
// passed to either party. Zero successors end the tape.
pub type Node=Seq<nat>;
pub struct Tree<C> {
    pub arity:spec_fn(Node)->nat,
    pub mass:spec_fn(Node,nat)->real,
    pub coin:spec_fn(Node,nat)->C,
}
pub open spec fn sum(n:nat,f:spec_fn(nat)->real)->real decreases n {
    if n==0 {0real} else {sum((n-1) as nat,f)+f((n-1) as nat)}
}
pub open spec fn avg(n:nat,w:spec_fn(nat)->real,f:spec_fn(nat)->real)->real {
    sum(n,|i:nat|w(i)*f(i))
}
pub open spec fn valid<C>(t:Tree<C>)->bool {
    forall|p:Node| (#[trigger] (t.arity)(p))>0 ==> {
        &&& sum((t.arity)(p),|i|(t.mass)(p,i))==1real
        &&& forall|i:nat| i<(t.arity)(p) ==> 0real<=#[trigger] (t.mass)(p,i)
    }
}
// A weighted per-branch inequality can be summed without any independence.
proof fn weighted(n:nat,w:spec_fn(nat)->real,x:spec_fn(nat)->real,y:spec_fn(nat)->real,
    b:spec_fn(nat)->real,r:real)
    requires forall|i:nat| i<n ==> (0real<=#[trigger] w(i) && (w(i)>0real ==> x(i)<=y(i)+b(i)+r)),
    ensures sum(n,|i|w(i)*x(i))<=sum(n,|i|w(i)*y(i))+sum(n,|i|w(i)*b(i))+sum(n,w)*r,
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        weighted(i,w,x,y,b,r);
        assert(w(i)*x(i)<=w(i)*y(i)+w(i)*b(i)+w(i)*r) by(nonlinear_arith)
            requires w(i)>=0real,w(i)>0real ==> x(i)<=y(i)+b(i)+r;
        assert((sum(i,w)+w(i))*r==sum(i,w)*r+w(i)*r) by(nonlinear_arith);
    }
}
proof fn zero(n:nat,w:spec_fn(nat)->real)
    ensures sum(n,|i:nat|w(i)*0real)==0real,
    decreases n,
{if n>0 {zero((n-1) as nat,w);}}

#[verifier::reject_recursive_types(P)]
pub struct Game<P,U,A> {pub env:j::Env<P,U>,pub host:j::Host<P,A>,pub test:j::Test<P>}
pub type Rates<S,P>=spec_fn(S,j::History<P>,Node)->real;
pub open spec fn children<S,C,P,U,A>(world:j::World<S,C,P,U,A>,g:Game<P,U,A>,t:Tree<C>,
    next:Rates<S,P>,s:S,h:j::History<P>,p:Node)->spec_fn(nat)->real {
    |i:nat| {
        let x=j::advance(world,g.host,s,h,(g.env)(h).unwrap(),(t.coin)(p,i));
        next(x.0,h.push(x.1),p.push(i))
    }
}
pub open spec fn rates<S,C,P,U,A>(world:j::World<S,C,P,U,A>,g:Game<P,U,A>,t:Tree<C>,d:nat)
    ->Rates<S,P> decreases d {
    let end=|_s:S,h:j::History<P>,_p:Node| if (g.test)(h) {1real} else {0real};
    if d==0 {end} else {
        let next=rates(world,g,t,(d-1) as nat);
        |s:S,h:j::History<P>,p:Node| if (t.arity)(p)==0 || (g.env)(h).is_none() {end(s,h,p)}
            else {avg((t.arity)(p),|i:nat|(t.mass)(p,i),children(world,g,t,next,s,h,p))}
    }
}
pub open spec fn rate<S,C,P,U,A>(world:j::World<S,C,P,U,A>,g:Game<P,U,A>,t:Tree<C>,
    s:S,h:j::History<P>,p:Node,d:nat)->real { rates(world,g,t,d)(s,h,p) }
#[verifier::auto_ext_equal(assert, ensures)]
proof fn reached_unit<S,C,P,U,A>(world:j::World<S,C,P,U,A>,g:Game<P,U,A>,t:Tree<C>,
    s:S,h:j::History<P>,p:Node,d:nat)
    requires reached_law(world,g,t,s,h,p,d),
    ensures 0real<=rate(world,g,t,s,h,p,d)<=1real,
    decreases d,
{
    reveal_with_fuel(rates,2);
    let n=(t.arity)(p);
    if d>0 && n>0 && (g.env)(h).is_some() {
        let w=|i:nat|(t.mass)(p,i);
        let f=children(world,g,t,rates(world,g,t,(d-1) as nat),s,h,p);
        let z=|_:nat|0real;
        assert forall|i:nat| i<n && w(i)>0real implies 0real<=#[trigger] f(i)<=1real by {
            let x=j::advance(world,g.host,s,h,(g.env)(h).unwrap(),(t.coin)(p,i));
            reached_unit(world,g,t,x.0,h.push(x.1),p.push(i),(d-1) as nat);
        }
        assert(sum(n,w)==1real);
        assert(rate(world,g,t,s,h,p,d)==avg(n,w,f));
        assert((|i:nat| w(i)*z(i)) =~= (|i:nat|w(i)*0real));
        weighted(n,w,f,z,z,1real); weighted(n,w,z,f,z,0real); zero(n,w);
    }
}
proof fn unit<S,C,P,U,A>(world:j::World<S,C,P,U,A>,g:Game<P,U,A>,t:Tree<C>,
    s:S,h:j::History<P>,p:Node,d:nat)
    requires valid(t),
    ensures 0real<=rate(world,g,t,s,h,p,d)<=1real,
{
    valid_reached(world,g,t,s,h,p,d);
    reached_unit(world,g,t,s,h,p,d);
}
pub type Bad<S,U,A,C>=spec_fn(S,U,A,C)->bool;
// Fee is fixed at the matched prefix before sampling the next outcome.
// Subtract it on every surviving branch, including retries with no progress.
pub open spec fn certified<S,C,P,U,A>(world:j::World<S,C,P,U,A>,g:Game<P,U,A>,t:Tree<C>,
    bad:Bad<S,U,A,C>,fee:spec_fn(Node)->real,s:S,h:j::History<P>,p:Node,d:nat,budget:real)->bool
    decreases d,
{
    budget>=0real && (d>0 && (t.arity)(p)>0 && (g.env)(h).is_some() ==> {
        let cmd=(g.env)(h).unwrap(); let a=(g.host)(j::host_history(h),cmd.1);
        &&& 0real<=fee(p)<=budget
        &&& avg((t.arity)(p),|i:nat|(t.mass)(p,i),|i:nat|if bad(s,cmd.0,a,(t.coin)(p,i)) {1real} else {0real})<=fee(p)
        &&& forall|i:nat| i<(t.arity)(p) && (t.mass)(p,i)>0real &&
            !bad(s,cmd.0,a,#[trigger] (t.coin)(p,i)) ==> {
            let x=j::advance(world,g.host,s,h,cmd,(t.coin)(p,i));
            certified(world,g,t,bad,fee,x.0,h.push(x.1),p.push(i),(d-1) as nat,budget-fee(p))
        }
    })
}

#[verifier::auto_ext_equal(assert, ensures)]
pub proof fn stopped<S,R,C,P,U,A>(l:j::World<S,C,P,U,A>,r:j::World<R,C,P,U,A>,
    related:spec_fn(S,R)->bool,bad:Bad<S,U,A,C>,fee:spec_fn(Node)->real,g:Game<P,U,A>,t:Tree<C>,
    s:S,v:R,h:j::History<P>,p:Node,d:nat,budget:real)
    requires valid(t),related(s,v),certified(l,g,t,bad,fee,s,h,p,d,budget),
        forall|s:S,v:R,u:U,a:A,c:C| related(s,v) && !bad(s,u,a,c) ==> {
            let x=#[trigger] l(s,u,a,c);let y=#[trigger] r(v,u,a,c);
            related(x.0,y.0) && x.1==y.1 && x.2==y.2
        },
    ensures -budget<=rate(l,g,t,s,h,p,d)-rate(r,g,t,v,h,p,d)<=budget,
    decreases d,
{
    reveal_with_fuel(rates,2);
    let n=(t.arity)(p);
    if d>0 && n>0 && (g.env)(h).is_some() {
        let cmd=(g.env)(h).unwrap();let a=(g.host)(j::host_history(h),cmd.1);
        let w=|i:nat|(t.mass)(p,i);
        let b=|i:nat| if bad(s,cmd.0,a,(t.coin)(p,i)) {1real} else {0real};
        let f=children(l,g,t,rates(l,g,t,(d-1) as nat),s,h,p);
        let k=children(r,g,t,rates(r,g,t,(d-1) as nat),v,h,p);
        let rem=budget-fee(p);
        // For zero-mass successors use a zero vote on both sides.
        let ff=|i:nat| if w(i)==0real {0real} else {f(i)};
        let kk=|i:nat| if w(i)==0real {0real} else {k(i)};
        assert forall|i:nat| i<n implies (#[trigger] ff(i)<=kk(i)+b(i)+rem &&
            kk(i)<=ff(i)+b(i)+rem) by {
            if w(i)>0real {
                let c=(t.coin)(p,i);
                let x=j::advance(l,g.host,s,h,cmd,c);
                let y=j::advance(r,g.host,v,h,cmd,c);
                if bad(s,cmd.0,a,c) {
                    unit(l,g,t,x.0,h.push(x.1),p.push(i),(d-1) as nat);
                    unit(r,g,t,y.0,h.push(y.1),p.push(i),(d-1) as nat);
                } else {
                    assert(x.1==y.1 && related(x.0,y.0));
                    stopped(l,r,related,bad,fee,g,t,x.0,y.0,h.push(x.1),p.push(i),(d-1) as nat,rem);
                }
            }
        }
        assert(sum(n,w)==1real);
        assert(avg(n,w,b)<=fee(p));
        assert(rate(l,g,t,s,h,p,d)==avg(n,w,f));
        assert(rate(r,g,t,v,h,p,d)==avg(n,w,k));
        weighted(n,w,ff,kk,b,rem); weighted(n,w,kk,ff,b,rem);
        assert((|i:nat|w(i)*ff(i)) =~= (|i:nat|w(i)*f(i)));
        assert((|i:nat|w(i)*kk(i)) =~= (|i:nat|w(i)*k(i)));
    }
}
}

verus! {
// The candidate clock sample is a public-driver output. Expose it as a
// read-return tick only on a read. O contains the other observations.
pub type Stamped<O>=(O,Option<nat>);
pub type ClockPlan<M,A,T,O>=counts::Plan<M,A,T,(O,nat)>;
pub open spec fn published<M,A,T,O>(plan:ClockPlan<M,A,T,O>)->counts::Plan<M,A,T,Stamped<O>> {
    |m:M,bit:Option<bool>,a:A,t:T| {
        let (next,e)=plan(m,bit,a,t);
        let ((o,tick),io)=e.observation;
        (next,app::Action{op:e.op,observation:((o,if io is Read {Some(tick)} else {None}),io)})
    }
}

// One joint draw sets the next transport state, read allowance and exact
// return tick. Private effects on other clock fields are outside this rule.
pub type Effect<M,A,K,T>=spec_fn(counts::Real<M>,Seq<u8>,A,(K,T),M,nat,nat)->(M,nat,nat);
pub open spec fn perturbed<M,A,K,T,O>(plan:ClockPlan<M,A,T,O>,effect:Effect<M,A,K,T>,
    s:counts::Real<M>,u:Seq<u8>,c:(K,T))->counts::Plan<M,A,T,Stamped<O>> {
    |m:M,bit:Option<bool>,a:A,t:T| {
        let (next,e)=plan(m,bit,a,t);
        let ((o,tick),io)=e.observation;
        match io {
            counts::Io::Read{request,grant}=>{
                let (other,allow,returned)=effect(s,u,a,c,next,grant,tick);
                (other,app::Action{op:e.op,observation:((o,Some(returned)),counts::Io::Read{request,grant:allow})})
            },
            _=>(next,app::Action{op:e.op,observation:((o,None),io)}),
        }
    }
}
pub type Public<O>=app::View<counts::Frame<O>>;
pub type Left<M>=(counts::Real<M>,st::Reader);
pub type Right<M>=((app::IdealState,app::Sim<(M,counts::State<nat>)>),st::Mailbox);

pub open spec fn actual<M,A,K,T,O>(plan:ClockPlan<M,A,T,O>,effect:Effect<M,A,K,T>,
    encode:counts::Packet<K>,eval:app::Eval<K>,done:app::Finish<K>,addr:j::Address)
    ->j::World<Left<M>,(K,T),Public<Stamped<O>>,st::Request,A> {
    |s:Left<M>,u:st::Request,a:A,c:(K,T)| {
        let alt=perturbed(plan,effect,s.0,u.0,c);
        st::stream(counts::body_world(alt,encode,eval,done,addr),addr,|r,n,a|st::cursor_read(r,n,a))(s,u,a,c)
    }
}
pub open spec fn ideal<M,A,K,T,O>(plan:ClockPlan<M,A,T,O>,eval:app::Eval<K>,
    done:app::Finish<K>,addr:j::Address)->j::World<Right<M>,(K,T),Public<Stamped<O>>,st::Request,A> {
    st::stream(app::simulator(counts::counter(published(plan)),eval,done,addr),addr,|r,n,a|st::mailbox_read(r,n,a))
}
pub open spec fn matches_state<M>(s:Left<M>,v:Right<M>)->bool {
    &&& v==(app::corresponding(counts::project(s.0)),st::pending(s.1))
    &&& s.0.latch==Some(true) && !s.0.consumed ==> s.0.worker.record.is_some()
    &&& s.0.consumed ==> s.0.worker==app::empty()
    &&& s.1.1 matches Some(cursor) ==> cursor.offset<=cursor.record.len()
}
// A read is charged once if its tick, effective count or successor driver
// state differs. Different allowances can yield the same effective count.
pub open spec fn discrepancy<M,A,K,T,O>(plan:ClockPlan<M,A,T,O>,effect:Effect<M,A,K,T>)
    ->Bad<Left<M>,st::Request,A,(K,T)> {
    |s:Left<M>,u:st::Request,a:A,c:(K,T)| {
        let (m,b)=s.0.machine;
        let (next,e)=published(plan)(m,s.0.latch,a,c.1);
        let (other,f)=perturbed(plan,effect,s.0,u.0,c)(m,s.0.latch,a,c.1);
        e.observation.0.1!=f.observation.0.1 || other!=next || counts::count(counts::remaining(b),e.observation.1)
                    !=counts::count(counts::remaining(b),f.observation.1)
    }
}

// A one-tick delay on one arm costs exactly that arm's probability,
// even when both reads have the same allowance and successor state.
pub proof fn one_tick_cost(s:Left<nat>,tick:nat,q:real)
    requires 0real<=q<=1real,
    ensures ({
        let plan:ClockPlan<nat,(),bool,()>=|m:nat,_b:Option<bool>,_a:(),_t:bool|
            (m,app::Action{op:app::Op::Idle,observation:(((),tick),counts::Io::Read{request:5,grant:3})});
        let effect:Effect<nat,(),(),bool>=|_s:counts::Real<nat>,_u:Seq<u8>,_a:(),c:((),bool),m:nat,g:nat,t:nat|
            (m,g,if c.1 {t+1} else {t});
        let bad=discrepancy(plan,effect);
        avg(2,|i:nat|if i==0 {1real-q} else {q},
              |i:nat|if bad(s,(seq![],st::Read::UpTo(0)),(),((),i==1)) {1real} else {0real})==q
    }),
{
    reveal_with_fuel(sum,3);
}

pub proof fn matched_handoff<M,A,K,T,O>(plan:ClockPlan<M,A,T,O>,effect:Effect<M,A,K,T>,
    encode:counts::Packet<K>,eval:app::Eval<K>,done:app::Finish<K>,addr:j::Address,
    s:Left<M>,v:Right<M>,u:st::Request,a:A,c:(K,T))
    requires matches_state(s,v),!discrepancy(plan,effect)(s,u,a,c),
    ensures ({
        let alt=perturbed(plan,effect,s.0,u.0,c);
        let x=counts::body_world(alt,encode,eval,done,addr)(s.0,u.0,a,c);
        let y=app::simulator(counts::counter(published(plan)),eval,done,addr)(v.0,u.0,a,c);
        &&& y.0==app::corresponding(counts::project(x.0)) && x.1==y.1 && x.2==y.2
        &&& x.0.latch==Some(true) && !x.0.consumed ==> x.0.worker.record.is_some()
        &&& x.0.consumed ==> x.0.worker==app::empty()
    }),
{
    let alt=perturbed(plan,effect,s.0,u.0,c);
    let op=alt(s.0.machine.0,s.0.latch,a,c.1).1.observation.1;
    let packet=encode(s.0.worker,u.0,c.0);
    counts::count_step(s.0.machine.1,op,packet);
    let b=counts::transfer(s.0.machine.1,op,packet).0;
    if let counts::State::Body(bytes)=b { if bytes.len()==0 {assert(bytes =~= seq![]);} }
    let x=counts::body_world(alt,encode,eval,done,addr)(s.0,u.0,a,c);
    let y=app::real(counts::counter(published(plan)),eval,done,addr)(counts::project(s.0),u.0,a,c);
    assert(counts::project(x.0)==y.0 && x.1==y.1 && x.2==y.2);
    app::corresponding_step(counts::counter(published(plan)),eval,done,addr,counts::project(s.0),u.0,a,c);
}

pub proof fn good_read<M,A,K,T,O>(plan:ClockPlan<M,A,T,O>,effect:Effect<M,A,K,T>,
    encode:counts::Packet<K>,eval:app::Eval<K>,done:app::Finish<K>,addr:j::Address,
    s:Left<M>,v:Right<M>,u:st::Request,a:A,c:(K,T))
    requires matches_state(s,v),!discrepancy(plan,effect)(s,u,a,c),
    ensures ({
        let x=actual(plan,effect,encode,eval,done,addr)(s,u,a,c);
        let y=ideal(plan,eval,done,addr)(v,u,a,c);
        &&& matches_state(x.0,y.0) && x.1==y.1 && x.2==y.2
    }),
{
    matched_handoff(plan,effect,encode,eval,done,addr,s,v,u,a,c);
    let alt=perturbed(plan,effect,s.0,u.0,c);
    let x=counts::body_world(alt,encode,eval,done,addr)(s.0,u.0,a,c);
    st::read_step(s.1,st::handoff(x.2,addr),u.1);
}

pub proof fn application_budget<M,A,K,T,O>(plan:ClockPlan<M,A,T,O>,effect:Effect<M,A,K,T>,
    encode:counts::Packet<K>,eval:app::Eval<K>,done:app::Finish<K>,addr:j::Address,m:M,
    g:Game<Public<Stamped<O>>,st::Request,A>,t:Tree<(K,T)>,fee:spec_fn(Node)->real,d:nat,eps:real)
    requires valid(t),0real<=eps<=1real, ({
        let s=app::Real{machine:(m,counts::State::Waiting),worker:app::empty(),latch:None,consumed:false};
        certified(actual(plan,effect,encode,eval,done,addr),g,t,discrepancy(plan,effect),fee,
            (s,(false,None)),seq![],seq![],d,eps)
    }),
    ensures ({
        let s=app::Real{machine:(m,counts::State::Waiting),worker:app::empty(),latch:None,consumed:false};
        let v=app::corresponding(counts::project(s));
        let x=rate(actual(plan,effect,encode,eval,done,addr),g,t,(s,(false,None)),seq![],seq![],d);
        let y=rate(ideal(plan,eval,done,addr),g,t,(v,(false,None)),seq![],seq![],d);
        -eps<=x-y<=eps
    }),
{
    let l=actual(plan,effect,encode,eval,done,addr);
    let r=ideal(plan,eval,done,addr);
    let bad=discrepancy(plan,effect);
    let rel=|s:Left<M>,v:Right<M>| matches_state(s,v);
    assert forall|s:Left<M>,v:Right<M>,u:st::Request,a:A,c:(K,T)| rel(s,v) && !bad(s,u,a,c) implies {
        let x=#[trigger] l(s,u,a,c); let y=#[trigger] r(v,u,a,c);
        rel(x.0,y.0) && x.1==y.1 && x.2==y.2
    } by { good_read(plan,effect,encode,eval,done,addr,s,v,u,a,c); }
    let s=app::Real{machine:(m,counts::State::Waiting),worker:app::empty(),latch:None,consumed:false};
    stopped(l,r,rel,bad,fee,g,t,(s,(false,None)),(app::corresponding(counts::project(s)),(false,None)),
        seq![],seq![],d,eps);
}
}

verus! {
// The two hidden states evolve separately even while their histories agree.
// A branch is charged once, at the first unequal observed round.
pub type PairedRates<S,R,P>=spec_fn(S,R,j::History<P>,Node)->real;
pub open spec fn first_difference<S,R,C,P,U,A>(l:j::World<S,C,P,U,A>,r:j::World<R,C,P,U,A>,
    g:Game<P,U,A>,t:Tree<C>,d:nat)->PairedRates<S,R,P> decreases d {
    if d==0 { |_s:S,_v:R,_h:j::History<P>,_p:Node|0real } else {
        let next=first_difference(l,r,g,t,(d-1) as nat);
        |s:S,v:R,h:j::History<P>,p:Node| {
            if (g.env)(h).is_none() || (t.arity)(p)==0 {0real} else {
                let cmd=(g.env)(h).unwrap();
                avg((t.arity)(p),|i:nat|(t.mass)(p,i),|i:nat|{
                    let c=(t.coin)(p,i);
                    let x=j::advance(l,g.host,s,h,cmd,c);
                    let y=j::advance(r,g.host,v,h,cmd,c);
                    if x.1!=y.1 {1real} else {next(x.0,y.0,h.push(x.1),p.push(i))}
                })
            }
        }
    }
}

#[verifier::auto_ext_equal(assert, ensures)]
proof fn reached_difference<S,R,C,P,U,A>(l:j::World<S,C,P,U,A>,r:j::World<R,C,P,U,A>,
    g:Game<P,U,A>,t:Tree<C>,s:S,v:R,h:j::History<P>,p:Node,d:nat)
    requires reached_law(l,g,t,s,h,p,d),reached_law(r,g,t,v,h,p,d),
    ensures ({
        let risk=first_difference(l,r,g,t,d)(s,v,h,p);
        -risk<=rate(l,g,t,s,h,p,d)-rate(r,g,t,v,h,p,d)<=risk
    }),
    decreases d,
{
    reveal_with_fuel(rates,2);
    reveal_with_fuel(first_difference,2);
    let n=(t.arity)(p);
    if d>0 && n>0 && (g.env)(h).is_some() {
        let cmd=(g.env)(h).unwrap();
        let w=|i:nat|(t.mass)(p,i);
        let k=(d-1) as nat;
        let f=children(l,g,t,rates(l,g,t,k),s,h,p);
        let z=children(r,g,t,rates(r,g,t,k),v,h,p);
        let b=|i:nat|{
            let c=(t.coin)(p,i);
            let x=j::advance(l,g.host,s,h,cmd,c);
            let y=j::advance(r,g.host,v,h,cmd,c);
            if x.1!=y.1 {1real} else {first_difference(l,r,g,t,k)(x.0,y.0,h.push(x.1),p.push(i))}
        };
        assert forall|i:nat| i<n && w(i)>0real implies (#[trigger] f(i)<=z(i)+b(i) && z(i)<=f(i)+b(i)) by {
            let c=(t.coin)(p,i);
            let x=j::advance(l,g.host,s,h,cmd,c);
            let y=j::advance(r,g.host,v,h,cmd,c);
            if x.1!=y.1 {
                reached_unit(l,g,t,x.0,h.push(x.1),p.push(i),k);
                reached_unit(r,g,t,y.0,h.push(y.1),p.push(i),k);
            } else {
                reached_difference(l,r,g,t,x.0,y.0,h.push(x.1),p.push(i),k);
            }
        }
        weighted(n,w,f,z,b,0real); weighted(n,w,z,f,b,0real);
        assert(rate(l,g,t,s,h,p,d)==avg(n,w,f));
        assert(rate(r,g,t,v,h,p,d)==avg(n,w,z));
        assert(first_difference(l,r,g,t,d)(s,v,h,p)==avg(n,w,b));
    }
}

pub proof fn observed_bound<S,R,C,P,U,A>(l:j::World<S,C,P,U,A>,r:j::World<R,C,P,U,A>,
    g:Game<P,U,A>,t:Tree<C>,s:S,v:R,h:j::History<P>,p:Node,d:nat)
    requires valid(t),
    ensures ({
        let risk=first_difference(l,r,g,t,d)(s,v,h,p);
        -risk<=rate(l,g,t,s,h,p,d)-rate(r,g,t,v,h,p,d)<=risk
    }),
{
    valid_reached(l,g,t,s,h,p,d);
    valid_reached(r,g,t,v,h,p,d);
    reached_difference(l,r,g,t,s,v,h,p,d);
}

// Each world reads only its own coordinate of the coupled tape.
pub open spec fn real_coordinate<S,C,D,P,U,A>(l:j::World<S,C,P,U,A>)->j::World<S,(C,D),P,U,A> {
    |s:S,u:U,a:A,c:(C,D)|l(s,u,a,c.0)
}
pub open spec fn ideal_coordinate<S,C,D,P,U,A>(r:j::World<S,D,P,U,A>)->j::World<S,(C,D),P,U,A> {
    |s:S,u:U,a:A,c:(C,D)|r(s,u,a,c.1)
}

pub proof fn application_observed_bound<S,C,M,A,K,T,O>(world:j::World<S,C,Public<Stamped<O>>,st::Request,A>,
    plan:ClockPlan<M,A,T,O>,eval:app::Eval<K>,done:app::Finish<K>,addr:j::Address,s:S,v:Right<M>,
    g:Game<Public<Stamped<O>>,st::Request,A>,t:Tree<(C,(K,T))>,d:nat)
    requires valid(t),
    ensures ({
        let l=real_coordinate(world);
        let r=ideal_coordinate(ideal(plan,eval,done,addr));
        let risk=first_difference(l,r,g,t,d)(s,v,seq![],seq![]);
        -risk<=rate(l,g,t,s,seq![],seq![],d)-rate(r,g,t,v,seq![],seq![],d)<=risk
    }),
{
    observed_bound(real_coordinate(world),ideal_coordinate(ideal(plan,eval,done,addr)),
        g,t,s,v,seq![],seq![],d);
}
}

verus! {
pub open spec fn retry_game(q:real)->(j::World<bool,bool,bool,(),()>,j::World<(),bool,bool,(),()>,Game<bool,(),()>,Tree<bool>) {
        let l:j::World<bool,bool,bool,(),()>=|saved:bool,_u:(),_a:(),coin:bool|(coin,saved,seq![]);
        let r:j::World<(),bool,bool,(),()>=|_s:(),_u:(),_a:(),_c:bool|((),false,seq![]);
        let g:Game<bool,(),()>=Game{env:|_h|Some(((),seq![])),host:|_h,_signal|(),
            test:|h:j::History<bool>|h.len()==2 && h[1].public};
        let t:Tree<bool>=Tree{arity:|p:Node|if p.len()==0 {2nat} else {1nat},
            mass:|p:Node,i:nat|if p.len()>0 {1real} else if i==0 {1real-q} else {q},
            coin:|p:Node,i:nat|p.len()==0 && i==1};
        (l,r,g,t)
}
// Both worlds hide the retry decision on round one. On round two the real
// world reports its saved flag. Only the rare child can produce a mismatch.
pub proof fn rare_retry(q:real)
    requires 0real<=q<=1real,
    ensures ({
        let (l,r,g,t)=retry_game(q);
        &&& first_difference(l,r,g,t,2)(false,(),seq![],seq![])==q
        &&& rate(l,g,t,false,seq![],seq![],2)-rate(r,g,t,(),seq![],seq![],2)==q
    }),
{
    reveal_with_fuel(sum,3);
    reveal_with_fuel(rates,3);
    reveal_with_fuel(first_difference,3);
    let (l,r,g,t)=retry_game(q);
    let h=seq![j::Round{signal:seq![],public:false,private:seq![]}];
    assert forall|i:nat| i<2 implies
        first_difference(l,r,g,t,1)(i==1,(),h,#[trigger] seq![i])==(if i==1 {1real} else {0real}) &&
        rate(l,g,t,i==1,h,seq![i],1)==(if i==1 {1real} else {0real}) &&
        rate(r,g,t,(),h,seq![i],1)==0real by {
        let x=j::advance(l,g.host,i==1,h,((),seq![]),false);
        assert(h.push(x.1)[1].public==(i==1));
    }
    let cmd=((),seq![]);
    assert forall|i:nat| i<2 implies {
        let x=#[trigger] j::advance(l,g.host,false,seq![],cmd,(t.coin)(seq![],i));
        &&& seq![x.1]==h
        &&& seq![].push(x.1)==h
        &&& seq![].push(i)==seq![i]
    } by {}

    let root:Node=seq![];
    let empty:j::History<bool>=seq![];
    assert(root.push(0nat)==seq![0nat] && root.push(1nat)==seq![1nat]);
    let x=j::advance(l,g.host,false,empty,cmd,false);
    let y=j::advance(r,g.host,(),empty,cmd,false);
    assert(x.1==y.1 && empty.push(x.1)==h && empty.push(y.1)==h);
    let other=j::advance(l,g.host,false,empty,cmd,true);
    assert(other.0 && other.1==y.1 && empty.push(other.1)==h);
    assert(j::advance(r,g.host,(),empty,cmd,true)==y);
    assert(first_difference(l,r,g,t,1)(false,(),h,seq![0nat])==0real);
    assert(first_difference(l,r,g,t,1)(true,(),h,seq![1nat])==1real);
    let branch=|i:nat|{
        let c=(t.coin)(root,i);
        let a=j::advance(l,g.host,false,empty,cmd,c);
        let b=j::advance(r,g.host,(),empty,cmd,c);
        if a.1!=b.1 {1real} else {first_difference(l,r,g,t,1)(a.0,b.0,empty.push(a.1),root.push(i))}
    };
    let w=|i:nat|(t.mass)(root,i);
    assert(branch(0)==0real && branch(1)==1real);
    assert(first_difference(l,r,g,t,2)(false,(),empty,root)==avg(2,w,branch));
    assert(avg(2,w,branch)==q);
    assert(rate(l,g,t,false,empty,root,2)==q);
    assert(rate(r,g,t,(),empty,root,2)==0real);

}
}

verus! {
// Each original startup law assigns probability to the same list of
// complete observed prefixes. Only their overlapping mass needs a
// continuation comparison. An unlisted outcome can occupy a one-sided bin.
pub open spec fn shared_mass(p:real,q:real)->real {if p<q {p} else {q}}
pub open spec fn retained(n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,e:spec_fn(nat)->real)->real {
    sum(n,|i:nat|shared_mass(p(i),q(i))*(1real-e(i)))
}

pub proof fn startup_overlap(n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    x:spec_fn(nat)->real,y:spec_fn(nat)->real,e:spec_fn(nat)->real)
    requires forall|i:nat| i<n ==> 0real<=#[trigger] p(i) && 0real<=q(i) &&
        0real<=x(i)<=1real && 0real<=y(i)<=1real && 0real<=e(i)<=1real &&
        (p(i)>0real && q(i)>0real ==> -e(i)<=x(i)-y(i)<=e(i)),
    ensures avg(n,p,x)-avg(n,q,y)<=sum(n,p)-retained(n,p,q,e),
        avg(n,q,y)-avg(n,p,x)<=sum(n,q)-retained(n,p,q,e),
        0real<=retained(n,p,q,e),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        startup_overlap(i,p,q,x,y,e);
        let a=p(i);let b=q(i);let l=x(i);let r=y(i);let err=e(i);
        let m=shared_mass(a,b);
        assert(0real<=m && m<=a && m<=b);
        assert(a*l-b*r<=a-m*(1real-err) && b*r-a*l<=b-m*(1real-err)
            && 0real<=m*(1real-err)) by(nonlinear_arith)
            requires 0real<=m<=a, m<=b,0real<=l<=1real,0real<=r<=1real,0real<=err<=1real,
                m==0real || -err<=l-r<=err;
    }
}

pub open spec fn launch_rate<S,C,P,U,A>(world:j::World<S,C,P,U,A>,state:Option<S>,
    g:Game<P,U,A>,t:Tree<C>,h:j::History<P>,d:nat)->real {
    match state {
        None=>if (g.test)(h) {1real} else {0real},
        Some(s)=>rate(world,g,t,s,h,seq![],d),
    }
}
pub open spec fn launch_cost<S,R,C,P,U,A>(l:j::World<S,C,P,U,A>,r:j::World<R,C,P,U,A>,
    ls:Option<S>,rs:Option<R>,g:Game<P,U,A>,t:Tree<C>,h:j::History<P>,d:nat)->real {
    if d==0 || (g.env)(h).is_none() || (t.arity)(seq![])==0 {0real} else {
        match (ls,rs) {
            (None,None)=>0real,
            (Some(s),Some(v))=>{
                let risk=first_difference(l,r,g,t,d)(s,v,h,seq![]);
                shared_mass(risk,1real)
            },
            _=>1real,
        }
    }
}
}

verus! {
// Apply after the complete startup prefix, including final visible cleanup
// on rejection. A later exit after a negative pidfd sample is in the live law.
pub open spec fn reservation_successor<S>(packet:Seq<u8>, exit_seen:bool, live:Option<S>)->Option<S> {
    if packet==seq![0x52u8] && !exit_seen {live} else {None}
}

pub proof fn rejected_reservations<S,R,C,P,U,A>(l:j::World<S,C,P,U,A>,r:j::World<R,C,P,U,A>,
    lp:Seq<u8>,rp:Seq<u8>,le:bool,re:bool,ls:Option<S>,rs:Option<R>,
    g:Game<P,U,A>,t:Tree<C>,h:j::History<P>,d:nat)
    requires lp!=seq![0x52u8] || le, rp!=seq![0x52u8] || re,
    ensures ({
        let left=reservation_successor(lp,le,ls);
        let right=reservation_successor(rp,re,rs);
        &&& launch_cost(l,r,left,right,g,t,h,d)==0real
        &&& launch_rate(l,left,g,t,h,d)==launch_rate(r,right,g,t,h,d)
    }),
{}

pub open spec fn launch_law<S,C,P,U,A>(world:j::World<S,C,P,U,A>,state:Option<S>,g:Game<P,U,A>,
    t:Tree<C>,h:j::History<P>,d:nat)->bool {
    match state {None=>true,Some(s)=>reached_law(world,g,t,s,h,seq![],d)}
}
pub proof fn reached_launch_step<S,R,C,P,U,A>(l:j::World<S,C,P,U,A>,r:j::World<R,C,P,U,A>,
    ls:Option<S>,rs:Option<R>,g:Game<P,U,A>,t:Tree<C>,h:j::History<P>,d:nat)
    requires launch_law(l,ls,g,t,h,d),launch_law(r,rs,g,t,h,d),
    ensures ({
        let x=launch_rate(l,ls,g,t,h,d); let y=launch_rate(r,rs,g,t,h,d);
        let e=launch_cost(l,r,ls,rs,g,t,h,d);
        &&& 0real<=x<=1real && 0real<=y<=1real && 0real<=e<=1real
        &&& -e<=x-y<=e
    }),
{
    reveal_with_fuel(rates,2);
    if let Some(s)=ls {reached_unit(l,g,t,s,h,seq![],d);}
    if let Some(v)=rs {reached_unit(r,g,t,v,h,seq![],d);}
    if ls.is_some() && rs.is_some() {
        reached_difference(l,r,g,t,ls.unwrap(),rs.unwrap(),h,seq![],d);
    }
}

pub proof fn launch_step<S,R,C,P,U,A>(l:j::World<S,C,P,U,A>,r:j::World<R,C,P,U,A>,
    ls:Option<S>,rs:Option<R>,g:Game<P,U,A>,t:Tree<C>,h:j::History<P>,d:nat)
    requires valid(t),
    ensures ({
        let x=launch_rate(l,ls,g,t,h,d); let y=launch_rate(r,rs,g,t,h,d);
        let e=launch_cost(l,r,ls,rs,g,t,h,d);
        &&& 0real<=x<=1real && 0real<=y<=1real && 0real<=e<=1real
        &&& -e<=x-y<=e
    }),
{
    if let Some(s)=ls {valid_reached(l,g,t,s,h,seq![],d);}
    if let Some(v)=rs {valid_reached(r,g,t,v,h,seq![],d);}
    reached_launch_step(l,r,ls,rs,g,t,h,d);
}
}

verus! {
proof fn two_terms(f:spec_fn(nat)->real)
    ensures sum(2,f)==f(0)+f(1),
{reveal_with_fuel(sum,3);}

proof fn retained_two(p:spec_fn(nat)->real,q:spec_fn(nat)->real,e:spec_fn(nat)->real)
    ensures retained(2,p,q,e)==shared_mass(p(0),q(0))*(1real-e(0))+shared_mass(p(1),q(1))*(1real-e(1)),
{two_terms(|i:nat|shared_mass(p(i),q(i))*(1real-e(i)));}

// Bin zero is ready, bin one is a common terminal failure. The indicated
// test accepts every real ready run and a 1-err fraction of ideal ready runs.
pub proof fn ready_or_failed(real_ready:real,ideal_ready:real,err:real)
    requires 0real<=ideal_ready<=real_ready<=1real,0real<=err<=1real,
    ensures ({
        let p=|i:nat|if i==0 {real_ready} else {1real-real_ready};
        let q=|i:nat|if i==0 {ideal_ready} else {1real-ideal_ready};
        let e=|i:nat|if i==0 {err} else {0real};
        let x=|i:nat|if i==0 {1real} else {0real};
        let y=|i:nat|if i==0 {1real-err} else {0real};
        &&& 1real-retained(2,p,q,e)==real_ready-ideal_ready+ideal_ready*err
        &&& avg(2,p,x)-avg(2,q,y)==1real-retained(2,p,q,e)
    }),
{
    let p=|i:nat|if i==0 {real_ready} else {1real-real_ready};
    let q=|i:nat|if i==0 {ideal_ready} else {1real-ideal_ready};
    let e=|i:nat|if i==0 {err} else {0real};
    let x=|i:nat|if i==0 {1real} else {0real};
    let y=|i:nat|if i==0 {1real-err} else {0real};
    reveal_with_fuel(sum,3);
    retained_two(p,q,e);
    two_terms(|i:nat|p(i)*x(i));
    two_terms(|i:nat|q(i)*y(i));
    assert(shared_mass(p(0),q(0))==ideal_ready && shared_mass(p(1),q(1))==1real-real_ready);
    assert(e(0)==err && e(1)==0real);
    assert(shared_mass(p(0),q(0))*(1real-e(0))==ideal_ready*(1real-err)) by(nonlinear_arith)
        requires shared_mass(p(0),q(0))==ideal_ready, e(0)==err;
    assert(shared_mass(p(1),q(1))*(1real-e(1))==1real-real_ready) by(nonlinear_arith)
        requires shared_mass(p(1),q(1))==1real-real_ready,e(1)==0real;
    assert(retained(2,p,q,e)==ideal_ready*(1real-err)+(1real-real_ready));
    assert(avg(2,p,x)==real_ready);
    assert(avg(2,q,y)==ideal_ready*(1real-err));
    assert(ideal_ready*(1real-err)==ideal_ready-ideal_ready*err) by(nonlinear_arith);
}
}

verus! {
// A certificate may ignore any bin by assigning it zero common mass.
pub open spec fn partial(n:nat,lower:spec_fn(nat)->real,upper:spec_fn(nat)->real)->real {
    sum(n,|i:nat|lower(i)*(1real-upper(i)))
}

pub proof fn partial_overlap(n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,e:spec_fn(nat)->real,
    lower:spec_fn(nat)->real,upper:spec_fn(nat)->real)
    requires forall|i:nat| i<n ==> 0real<=#[trigger] lower(i)<=shared_mass(p(i),q(i)) &&
        0real<=e(i)<=1real && (lower(i)>0real ==> e(i)<=upper(i)<=1real),
    ensures 0real<=partial(n,lower,upper)<=retained(n,p,q,e),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        partial_overlap(i,p,q,e,lower,upper);
        let a=lower(i);let m=shared_mass(p(i),q(i));let u=upper(i);let err=e(i);
        assert(0real<=a*(1real-u)<=m*(1real-err)) by(nonlinear_arith)
            requires 0real<=a<=m,0real<=err<=1real,a==0real || err<=u<=1real;
    }
}

// The bins partition whole stopped executions. A bin may be a reached
// public history together with occupancy there; all other runs can have
// zero overlap credit. The two original laws may reach it at different rates.
pub proof fn stopped_bin_certificate(n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    x:spec_fn(nat)->real,y:spec_fn(nat)->real,lower:spec_fn(nat)->real,cap:spec_fn(nat)->real)
    requires sum(n,p)==1real,sum(n,q)==1real,
        forall|i:nat|i<n ==> 0real<=#[trigger] lower(i)<=shared_mass(p(i),q(i)) &&
            0real<=x(i)<=1real && 0real<=y(i)<=1real && 0real<=cap(i)<=1real &&
            (lower(i)>0real ==> -cap(i)<=x(i)-y(i)<=cap(i)),
    ensures ({
        let advantage=avg(n,p,x)-avg(n,q,y);
        let limit=1real-partial(n,lower,cap);
        -limit<=advantage<=limit
    }),
{
    let e=|i:nat|if lower(i)>0real {cap(i)} else {1real};
    assert forall|i:nat|i<n implies 0real<=#[trigger] p(i) && 0real<=q(i) &&
        0real<=x(i)<=1real && 0real<=y(i)<=1real && 0real<=e(i)<=1real &&
        (p(i)>0real && q(i)>0real ==> -e(i)<=x(i)-y(i)<=e(i)) by {
        assert(0real<=lower(i)<=shared_mass(p(i),q(i)));
    }
    startup_overlap(n,p,q,x,y,e);
    partial_overlap(n,p,q,e,lower,cap);
}

}

verus! {
pub open spec fn event_mass(n:nat,p:spec_fn(nat)->real,group:spec_fn(nat)->bool)->real {
    sum(n,|i:nat|if group(i) {p(i)} else {0real})
}

pub open spec fn group_success(n:nat,p:spec_fn(nat)->real,e:spec_fn(nat)->real,
    group:spec_fn(nat)->bool)->real {
    sum(n,|i:nat|if group(i) {p(i)*(1real-e(i))} else {0real})
}

// The maximizing shortfall event need not be known to the certificate issuer:
// a uniform additive slack on every subevent of group also covers this event.
pub open spec fn group_credit(n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    e:spec_fn(nat)->real,group:spec_fn(nat)->bool,scale:real)->real {
    let deficit=|i:nat|group(i) && q(i)<scale*p(i);
    scale*(group_success(n,p,e,group)-event_mass(n,p,deficit))+event_mass(n,q,deficit)
}

pub proof fn group_certificate(n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    e:spec_fn(nat)->real,group:spec_fn(nat)->bool,scale:real,usable:real,slack:real)
    requires 0real<=scale<=1real, usable<=group_success(n,p,e,group),
        forall|event:spec_fn(nat)->bool|
            (forall|i:nat| i<n && #[trigger] event(i) ==> group(i)) ==>
            scale*event_mass(n,p,event)-#[trigger] event_mass(n,q,event)<=slack,
    ensures scale*usable-slack<=group_credit(n,p,q,e,group,scale),
{
    let deficit=|i:nat|group(i) && q(i)<scale*p(i);
    assert forall|i:nat| i<n && #[trigger] deficit(i) implies group(i) by {}
    assert(scale*event_mass(n,p,deficit)-event_mass(n,q,deficit)<=slack);
    assert(scale*usable-slack<=scale*(group_success(n,p,e,group)-event_mass(n,p,deficit))
            +event_mass(n,q,deficit)) by(nonlinear_arith)
        requires scale>=0real,usable<=group_success(n,p,e,group),
            scale*event_mass(n,p,deficit)-event_mass(n,q,deficit)<=slack;
}

pub proof fn group_overlap(n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    e:spec_fn(nat)->real,group:spec_fn(nat)->bool,scale:real)
    requires 0real<=scale<=1real,
        forall|i:nat| i<n ==> 0real<=#[trigger] p(i) && 0real<=q(i) && 0real<=e(i)<=1real,
    ensures group_credit(n,p,q,e,group,scale)<=retained(n,p,q,e),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        group_overlap(i,p,q,e,group,scale);
        let a=p(i);let b=q(i);let success=1real-e(i);
        let deficit=group(i) && b<scale*a;
        let common=shared_mass(a,b);
        let gain=if group(i) {a*success} else {0real};
        let lost=if deficit {a} else {0real};
        let recovered=if deficit {b} else {0real};
        assert(scale*(gain-lost)+recovered<=common*success) by(nonlinear_arith)
            requires 0real<=scale<=1real,0real<=a,0real<=b,0real<=success<=1real,
                common==if a<b {a} else {b},
                gain==if group(i) {a*success} else {0real},
                lost==if group(i) && b<scale*a {a} else {0real},
                recovered==if group(i) && b<scale*a {b} else {0real};
        assert(group_credit(n,p,q,e,group,scale)==group_credit(i,p,q,e,group,scale)
                +scale*(gain-lost)+recovered) by {
            let bad=|k:nat|group(k) && q(k)<scale*p(k);
            let mass=sum(i,|k:nat|if group(k) {p(k)*(1real-e(k))} else {0real});
            let short=event_mass(i,p,bad);
            assert(scale*((mass+gain)-(short+lost))==scale*(mass-short)+scale*(gain-lost))
                by(nonlinear_arith);
        }
        assert(retained(n,p,q,e)==retained(i,p,q,e)+common*success);
        assert(group_credit(n,p,q,e,group,scale)<=retained(n,p,q,e));
    } else {
        let deficit=|i:nat|group(i) && q(i)<scale*p(i);
        assert(group_success(n,p,e,group)==0real);
        assert(event_mass(n,p,deficit)==0real && event_mass(n,q,deficit)==0real);
        assert(scale*0real==0real) by(nonlinear_arith);
        assert(group_credit(n,p,q,e,group,scale)==0real);
        assert(retained(n,p,q,e)==0real);
    }
}
}

verus! {
// A finite partial coupling. Multiple witness atoms may spend mass from
// the same original startup bin. Both marginal budgets count all uses.
pub open spec fn projected_mass(m:nat,w:spec_fn(nat)->real,bin:spec_fn(nat)->nat,i:nat)->real {
    event_mass(m,w,|j:nat|bin(j)==i)
}
pub open spec fn coupled_credit(n:nat,m:nat,w:spec_fn(nat)->real,
    left:spec_fn(nat)->nat,right:spec_fn(nat)->nat,e:spec_fn(nat)->real)->real {
    sum(m,|j:nat|if left(j)<n && left(j)==right(j) {w(j)*(1real-e(left(j)))} else {0real})
}

proof fn coupling_bin(n:nat,m:nat,w:spec_fn(nat)->real,left:spec_fn(nat)->nat,
    right:spec_fn(nat)->nat,e:spec_fn(nat)->real)
    requires forall|j:nat| j<m ==> 0real<=#[trigger] w(j),
    ensures ({
        let both=event_mass(m,w,|j:nat|left(j)==n && right(j)==n);
        &&& 0real<=both<=projected_mass(m,w,left,n)
        &&& both<=projected_mass(m,w,right,n)
        &&& coupled_credit(n+1,m,w,left,right,e)==coupled_credit(n,m,w,left,right,e)+both*(1real-e(n))
    }),
    decreases m,
{
    if m>0 {
        let j=(m-1) as nat;
        coupling_bin(n,j,w,left,right,e);
        let old=event_mass(j,w,|k:nat|left(k)==n && right(k)==n);
        let add=if left(j)==n && right(j)==n {w(j)} else {0real};
        assert((old+add)*(1real-e(n))==old*(1real-e(n))+add*(1real-e(n))) by(nonlinear_arith);
    }
}

pub proof fn startup_coupling(n:nat,m:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    e:spec_fn(nat)->real,w:spec_fn(nat)->real,left:spec_fn(nat)->nat,right:spec_fn(nat)->nat)
    requires forall|j:nat| j<m ==> 0real<=#[trigger] w(j),
        forall|i:nat| i<n ==> 0real<=#[trigger] p(i) && 0real<=q(i) && 0real<=e(i)<=1real &&
            projected_mass(m,w,left,i)<=p(i) && projected_mass(m,w,right,i)<=q(i),
    ensures coupled_credit(n,m,w,left,right,e)<=retained(n,p,q,e),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        startup_coupling(i,m,p,q,e,w,left,right);
        coupling_bin(i,m,w,left,right,e);
        let both=event_mass(m,w,|j:nat|left(j)==i && right(j)==i);
        let common=shared_mass(p(i),q(i));
        assert(both*(1real-e(i))<=common*(1real-e(i))) by(nonlinear_arith)
            requires both<=common,e(i)<=1real;
    } else {
        coupling_empty(m,w,left,right,e);
    }
}

proof fn coupling_empty(m:nat,w:spec_fn(nat)->real,left:spec_fn(nat)->nat,right:spec_fn(nat)->nat,
    e:spec_fn(nat)->real)
    ensures coupled_credit(0,m,w,left,right,e)==0real,
    decreases m,
{if m>0 {coupling_empty((m-1) as nat,w,left,right,e);}}
}

verus! {
proof fn identity_mass(m:nat,w:spec_fn(nat)->real,i:nat)
    ensures projected_mass(m,w,|j:nat|j,i)==if i<m {w(i)} else {0real},
    decreases m,
{if m>0 {identity_mass((m-1) as nat,w,i);}}

proof fn diagonal_credit(n:nat,m:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,e:spec_fn(nat)->real)
    requires m<=n,
    ensures coupled_credit(n,m,|j:nat|shared_mass(p(j),q(j)),|j:nat|j,|j:nat|j,e)==retained(m,p,q,e),
    decreases m,
{if m>0 {diagonal_credit(n,(m-1) as nat,p,q,e);}}

pub proof fn optimal_startup_coupling(n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,e:spec_fn(nat)->real)
    requires forall|i:nat| i<n ==> 0real<=#[trigger] p(i) && 0real<=q(i),
    ensures ({
        let w=|j:nat|shared_mass(p(j),q(j));
        let id=|j:nat|j;
        &&& forall|i:nat| i<n ==> 0real<=#[trigger] w(i)
        &&& forall|i:nat| i<n ==> #[trigger] projected_mass(n,w,id,i)<=p(i)
                && projected_mass(n,w,id,i)<=q(i)
        &&& coupled_credit(n,n,w,id,id,e)==retained(n,p,q,e)
    }),
{
    let w=|j:nat|shared_mass(p(j),q(j));
    let id=|j:nat|j;
    assert forall|i:nat| i<n implies #[trigger] projected_mass(n,w,id,i)<=p(i)
            && projected_mass(n,w,id,i)<=q(i) by {identity_mass(n,w,i);}
    diagonal_credit(n,n,p,q,e);
}
}

verus! {
// Project witness rewards onto their original marginal bins. Atoms outside
// the prefix contribute zero. Source and target can use different label sets.
pub open spec fn projected_reward(n:nat,m:nat,w:spec_fn(nat)->real,bin:spec_fn(nat)->nat,
    reward:spec_fn(nat)->real)->real {
    sum(m,|j:nat|if bin(j)<n {w(j)*reward(bin(j))} else {0real})
}
pub(crate) proof fn reward_bin(n:nat,m:nat,w:spec_fn(nat)->real,bin:spec_fn(nat)->nat,reward:spec_fn(nat)->real)
    ensures projected_reward(0,m,w,bin,reward)==0real,
        projected_reward(n+1,m,w,bin,reward)==projected_reward(n,m,w,bin,reward)
            +projected_mass(m,w,bin,n)*reward(n),
    decreases m,
{
    if m>0 {
        let j=(m-1) as nat;
        reward_bin(n,j,w,bin,reward);
        let old=projected_mass(j,w,bin,n);
        let add=if bin(j)==n {w(j)} else {0real};
        assert((old+add)*reward(n)==old*reward(n)+add*reward(n)) by(nonlinear_arith);
    }
}
proof fn reward_budget(n:nat,m:nat,w:spec_fn(nat)->real,bin:spec_fn(nat)->nat,
    p:spec_fn(nat)->real,reward:spec_fn(nat)->real)
    requires forall|i:nat| i<n ==> projected_mass(m,w,bin,i)<=#[trigger] p(i) && 0real<=reward(i),
    ensures projected_reward(n,m,w,bin,reward)<=avg(n,p,reward),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        reward_budget(i,m,w,bin,p,reward);
        reward_bin(i,m,w,bin,reward);
        assert(projected_mass(m,w,bin,i)*reward(i)<=p(i)*reward(i)) by(nonlinear_arith)
            requires projected_mass(m,w,bin,i)<=p(i),0real<=reward(i);
    } else {reward_bin(0,m,w,bin,reward);}
}

proof fn complementary(n:nat,p:spec_fn(nat)->real,x:spec_fn(nat)->real)
    ensures avg(n,p,|i:nat|1real-x(i))==sum(n,p)-avg(n,p,x),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        complementary(i,p,x);
        assert(p(i)*(1real-x(i))==p(i)-p(i)*x(i)) by(nonlinear_arith);
    }
}

proof fn pair_rewards(a:nat,b:nat,m:nat,w:spec_fn(nat)->real,l:spec_fn(nat)->nat,r:spec_fn(nat)->nat,
    x:spec_fn(nat)->real,y:spec_fn(nat)->real,e:spec_fn(nat)->real)
    requires forall|j:nat| j<m ==> 0real<=#[trigger] w(j) && l(j)<a && r(j)<b &&
        -e(j)<=x(l(j))-y(r(j))<=e(j),
    ensures avg(m,w,|j:nat|1real-e(j))<=projected_reward(a,m,w,l,|i:nat|1real-x(i))+projected_reward(b,m,w,r,y),
        avg(m,w,|j:nat|1real-e(j))<=projected_reward(a,m,w,l,x)+projected_reward(b,m,w,r,|i:nat|1real-y(i)),
    decreases m,
{
    if m>0 {
        let j=(m-1) as nat;
        pair_rewards(a,b,j,w,l,r,x,y,e);
        let u=x(l(j));let v=y(r(j));let err=e(j);let mass=w(j);
        assert(mass*(1real-err)<=mass*(1real-u)+mass*v &&
            mass*(1real-err)<=mass*u+mass*(1real-v)) by(nonlinear_arith)
            requires mass>=0real,-err<=u-v<=err;
    }
}

pub proof fn transport_bound(a:nat,b:nat,m:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    w:spec_fn(nat)->real,l:spec_fn(nat)->nat,r:spec_fn(nat)->nat,
    x:spec_fn(nat)->real,y:spec_fn(nat)->real,e:spec_fn(nat)->real)
    requires sum(a,p)==1real,sum(b,q)==1real,
        forall|i:nat| i<a ==> projected_mass(m,w,l,i)<=#[trigger] p(i) && 0real<=x(i)<=1real,
        forall|i:nat| i<b ==> projected_mass(m,w,r,i)<=#[trigger] q(i) && 0real<=y(i)<=1real,
        forall|j:nat| j<m ==> 0real<=#[trigger] w(j) && l(j)<a && r(j)<b &&
            -e(j)<=x(l(j))-y(r(j))<=e(j),
    ensures ({
        let bound=1real-avg(m,w,|j:nat|1real-e(j));
        -bound<=avg(a,p,x)-avg(b,q,y)<=bound
    }),
{
    reward_budget(a,m,w,l,p,x);
    reward_budget(a,m,w,l,p,|i:nat|1real-x(i));
    reward_budget(b,m,w,r,q,y);
    reward_budget(b,m,w,r,q,|i:nat|1real-y(i));
    complementary(a,p,x);
    complementary(b,q,y);
    pair_rewards(a,b,m,w,l,r,x,y,e);
}
}

verus! {
// Original acceptance and rejection mass are two distinct marginal budgets.
pub open spec fn outcome_fits(n:nat,m:nat,w:spec_fn(nat)->real,bin:spec_fn(nat)->nat,
    rate:spec_fn(nat)->real,p:spec_fn(nat)->real,x:spec_fn(nat)->real)->bool {
    forall|i:nat| i<n ==> projected_mass(m,|j:nat|w(j)*rate(j),bin,i)<=#[trigger] p(i)*x(i)
        && projected_mass(m,|j:nat|w(j)*(1real-rate(j)),bin,i)<=p(i)*(1real-x(i))
}

proof fn unit_projection(n:nat,m:nat,mass:spec_fn(nat)->real,bin:spec_fn(nat)->nat)
    requires forall|j:nat| j<m ==> #[trigger] bin(j)<n,
    ensures projected_reward(n,m,mass,bin,|_:nat|1real)==sum(m,mass),
    decreases m,
{if m>0 {unit_projection(n,(m-1) as nat,mass,bin);}}

proof fn outcome_total(n:nat,m:nat,mass:spec_fn(nat)->real,bin:spec_fn(nat)->nat,budget:spec_fn(nat)->real)
    requires forall|j:nat| j<m ==> #[trigger] bin(j)<n,
        forall|i:nat| i<n ==> projected_mass(m,mass,bin,i)<=#[trigger] budget(i),
    ensures sum(m,mass)<=sum(n,budget),
{
    reward_budget(n,m,mass,bin,budget,|_:nat|1real);
    unit_projection(n,m,mass,bin);
    let one=|_:nat|1real;
    assert((|i:nat|budget(i)*one(i))=~=budget);
    assert(avg(n,budget,one)==sum(n,budget));
    assert(projected_reward(n,m,mass,bin,one)<=avg(n,budget,one));
    assert(projected_reward(n,m,mass,bin,one)==sum(m,mass));
}

proof fn mixed_rewards(m:nat,w:spec_fn(nat)->real,u:spec_fn(nat)->real,v:spec_fn(nat)->real,e:spec_fn(nat)->real)
    requires forall|j:nat| j<m ==> 0real<=#[trigger] w(j) && -e(j)<=u(j)-v(j)<=e(j),
    ensures avg(m,w,|j:nat|1real-e(j))<=avg(m,w,|j:nat|1real-u(j))+avg(m,w,v),
        avg(m,w,|j:nat|1real-e(j))<=avg(m,w,u)+avg(m,w,|j:nat|1real-v(j)),
    decreases m,
{
    if m>0 {
        let j=(m-1) as nat;
        mixed_rewards(j,w,u,v,e);
        assert(w(j)*(1real-e(j))<=w(j)*(1real-u(j))+w(j)*v(j) &&
            w(j)*(1real-e(j))<=w(j)*u(j)+w(j)*(1real-v(j))) by(nonlinear_arith)
            requires w(j)>=0real,-e(j)<=u(j)-v(j)<=e(j);
    }
}

pub proof fn mixture_bound(a:nat,b:nat,m:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    w:spec_fn(nat)->real,l:spec_fn(nat)->nat,r:spec_fn(nat)->nat,x:spec_fn(nat)->real,y:spec_fn(nat)->real,
    u:spec_fn(nat)->real,v:spec_fn(nat)->real,e:spec_fn(nat)->real)
    requires sum(a,p)==1real,sum(b,q)==1real,outcome_fits(a,m,w,l,u,p,x),outcome_fits(b,m,w,r,v,q,y),
        forall|j:nat| j<m ==> 0real<=#[trigger] w(j) && l(j)<a && r(j)<b && -e(j)<=u(j)-v(j)<=e(j),
    ensures ({
        let bound=1real-avg(m,w,|j:nat|1real-e(j));
        -bound<=avg(a,p,x)-avg(b,q,y)<=bound
    }),
{
    assert forall|j:nat| j<m implies #[trigger] l(j)<a && r(j)<b by {assert(w(j)>=0real);}
    assert forall|j:nat| j<m implies #[trigger] r(j)<b by {assert(w(j)>=0real);}
    outcome_total(a,m,|j:nat|w(j)*u(j),l,|i:nat|p(i)*x(i));
    outcome_total(a,m,|j:nat|w(j)*(1real-u(j)),l,|i:nat|p(i)*(1real-x(i)));
    outcome_total(b,m,|j:nat|w(j)*v(j),r,|i:nat|q(i)*y(i));
    outcome_total(b,m,|j:nat|w(j)*(1real-v(j)),r,|i:nat|q(i)*(1real-y(i)));
    let nu=|j:nat|1real-u(j);let nv=|j:nat|1real-v(j);
    let nx=|i:nat|1real-x(i);let ny=|i:nat|1real-y(i);
    assert((|j:nat|w(j)*nu(j))=~=(|j:nat|w(j)*(1real-u(j))));
    assert((|j:nat|w(j)*nv(j))=~=(|j:nat|w(j)*(1real-v(j))));
    assert((|i:nat|p(i)*nx(i))=~=(|i:nat|p(i)*(1real-x(i))));
    assert((|i:nat|q(i)*ny(i))=~=(|i:nat|q(i)*(1real-y(i))));
    assert(avg(m,w,u)<=avg(a,p,x) && avg(m,w,nu)<=avg(a,p,nx));
    assert(avg(m,w,v)<=avg(b,q,y) && avg(m,w,nv)<=avg(b,q,ny));
    mixed_rewards(m,w,u,v,e);
    complementary(a,p,x);
    complementary(b,q,y);
}
}

verus! {
// All rows use the same finite partition by complete stopped observations.
// Each edge and each original startup state has its own conditional law.
pub type HistoryLaw=spec_fn(nat,nat)->real;
pub open spec fn history_total(k:nat,law:HistoryLaw,i:nat)->real {sum(k,|h:nat|law(i,h))}
pub open spec fn event_rate(k:nat,law:HistoryLaw,i:nat,test:spec_fn(nat)->bool)->real {
    event_mass(k,|h:nat|law(i,h),test)
}
pub open spec fn history_fits(n:nat,m:nat,k:nat,w:spec_fn(nat)->real,bin:spec_fn(nat)->nat,
    edge:HistoryLaw,p:spec_fn(nat)->real,original:HistoryLaw)->bool {
    forall|i:nat,h:nat| i<n && h<k ==>
        projected_mass(m,|j:nat|w(j)*edge(j,h),bin,i)<=p(i)*#[trigger] original(i,h)
}

proof fn event_column(k:nat,m:nat,w:spec_fn(nat)->real,bin:spec_fn(nat)->nat,i:nat,
    edge:HistoryLaw,test:spec_fn(nat)->bool)
    ensures ({
        let before=|j:nat|w(j)*event_rate(k,edge,j,test);
        let after=|j:nat|w(j)*event_rate(k+1,edge,j,test);
        projected_mass(m,after,bin,i)==projected_mass(m,before,bin,i)+
            if test(k) {projected_mass(m,|j:nat|w(j)*edge(j,k),bin,i)} else {0real}
    }),
    decreases m,
{
    if m>0 {
        let j=(m-1) as nat;
        event_column(k,j,w,bin,i,edge,test);
        let prior=event_rate(k,edge,j,test);
        let extra=if test(k) {edge(j,k)} else {0real};
        assert(event_rate(k+1,edge,j,test)==prior+extra);
        assert(w(j)*(prior+extra)==w(j)*prior+w(j)*extra) by(nonlinear_arith);
    }
}

proof fn empty_event_mass(m:nat,w:spec_fn(nat)->real,bin:spec_fn(nat)->nat,i:nat,
    edge:HistoryLaw,test:spec_fn(nat)->bool)
    ensures projected_mass(m,|j:nat|w(j)*event_rate(0,edge,j,test),bin,i)==0real,
    decreases m,
{if m>0 {empty_event_mass((m-1) as nat,w,bin,i,edge,test);}}

pub proof fn history_event(n:nat,m:nat,k:nat,w:spec_fn(nat)->real,bin:spec_fn(nat)->nat,
    edge:HistoryLaw,p:spec_fn(nat)->real,original:HistoryLaw,i:nat,test:spec_fn(nat)->bool)
    requires i<n,history_fits(n,m,k,w,bin,edge,p,original),
    ensures projected_mass(m,|j:nat|w(j)*event_rate(k,edge,j,test),bin,i)<=p(i)*event_rate(k,original,i,test),
    decreases k,
{
    if k>0 {
        let h=(k-1) as nat;
        history_event(n,m,h,w,bin,edge,p,original,i,test);
        event_column(h,m,w,bin,i,edge,test);
        let old=event_rate(h,original,i,test);
        let extra=if test(h) {original(i,h)} else {0real};
        assert(event_rate(k,original,i,test)==old+extra);
        assert(p(i)*(old+extra)==p(i)*old+p(i)*extra) by(nonlinear_arith);
    } else {empty_event_mass(m,w,bin,i,edge,test);}
}

proof fn event_complement(k:nat,law:HistoryLaw,i:nat,test:spec_fn(nat)->bool)
    ensures event_rate(k,law,i,|h:nat|!test(h))+event_rate(k,law,i,test)==sum(k,|h:nat|law(i,h)),
    decreases k,
{if k>0 {event_complement((k-1) as nat,law,i,test);}}

pub proof fn history_outcomes(n:nat,m:nat,k:nat,w:spec_fn(nat)->real,bin:spec_fn(nat)->nat,
    edge:HistoryLaw,p:spec_fn(nat)->real,original:HistoryLaw,test:spec_fn(nat)->bool)
    requires history_fits(n,m,k,w,bin,edge,p,original),
        forall|j:nat| j<m ==> #[trigger] history_total(k,edge,j)==1real,
        forall|i:nat| i<n ==> #[trigger] history_total(k,original,i)==1real,
    ensures outcome_fits(n,m,w,bin,|j:nat|event_rate(k,edge,j,test),p,|i:nat|event_rate(k,original,i,test)),
{
    let no=|h:nat|!test(h);
    let u=|j:nat|event_rate(k,edge,j,test);
    let x=|i:nat|event_rate(k,original,i,test);
    assert forall|i:nat| i<n implies
        projected_mass(m,|j:nat|w(j)*u(j),bin,i)<=#[trigger] p(i)*x(i)
        && projected_mass(m,|j:nat|w(j)*(1real-u(j)),bin,i)<=p(i)*(1real-x(i)) by {
        history_event(n,m,k,w,bin,edge,p,original,i,test);
        history_event(n,m,k,w,bin,edge,p,original,i,no);
        assert(history_total(k,original,i)==1real);
        event_complement(k,original,i,test);
        complement_projection(k,m,w,bin,i,edge,test);
        assert(event_rate(k,original,i,no)==1real-x(i));
        assert((|j:nat|w(j)*u(j))=~=(|j:nat|w(j)*event_rate(k,edge,j,test)));
        assert((|j:nat|w(j)*(1real-u(j)))=~=(|j:nat|w(j)*(1real-event_rate(k,edge,j,test))));
        assert((|j:nat|w(j)*event_rate(k,edge,j,no))=~=(|j:nat|w(j)*event_rate(k,edge,j,|h:nat|!test(h))));

    }
}

proof fn complement_projection(k:nat,m:nat,w:spec_fn(nat)->real,bin:spec_fn(nat)->nat,
    i:nat,edge:HistoryLaw,test:spec_fn(nat)->bool)
    requires forall|j:nat| j<m ==> #[trigger] history_total(k,edge,j)==1real,
    ensures projected_mass(m,|j:nat|w(j)*(1real-event_rate(k,edge,j,test)),bin,i)==
        projected_mass(m,|j:nat|w(j)*event_rate(k,edge,j,|h:nat|!test(h)),bin,i),
    decreases m,
{
    if m>0 {
        let j=(m-1) as nat;
        complement_projection(k,j,w,bin,i,edge,test);
        assert(history_total(k,edge,j)==1real);
        event_complement(k,edge,j,test);
    }
}
}

verus! {
pub type TerminalRows=spec_fn(Node)->spec_fn(nat)->real;

pub open spec fn terminal_rows<S,C,P,U,A>(world:j::World<S,C,P,U,A>,g:Game<P,U,A>,t:Tree<C>,s:S,
    h:j::History<P>,node:Node,d:nat,labels:Seq<j::History<P>>,index:spec_fn(j::History<P>)->nat,
    rows:TerminalRows)->bool decreases d {
    let n=(t.arity)(node);
    if d==0 || n==0 || (g.env)(h).is_none() {
        index(h)<labels.len() && labels[index(h) as int]==h &&
            forall|k:nat| k<labels.len() ==> #[trigger] (rows(node))(k)==if k==index(h) {1real} else {0real}
    } else {
        &&& forall|k:nat| k<labels.len() ==> #[trigger] (rows(node))(k)==
            avg(n,|j:nat|(t.mass)(node,j),|j:nat|(rows(node.push(j)))(k))
        &&& forall|j:nat| j<n && (t.mass)(node,j)!=0real ==> {
            let next=j::advance(world,g.host,s,h,(g.env)(h).unwrap(),#[trigger] (t.coin)(node,j));
            terminal_rows(world,g,t,next.0,h.push(next.1),node.push(j),(d-1) as nat,labels,index,rows)
        }
    }
}
pub(crate) proof fn finite_terms(n:nat,f:spec_fn(nat)->real,g:spec_fn(nat)->real)
    requires forall|i:nat| i<n ==> #[trigger] f(i)==g(i),
    ensures sum(n,f)==sum(n,g), decreases n,
{if n>0 {finite_terms((n-1) as nat,f,g);}}

proof fn point_event(k:nat,law:spec_fn(nat)->real,one:nat,pick:spec_fn(nat)->bool)
    requires forall|i:nat| i<k ==> #[trigger] law(i)==if i==one {1real} else {0real},
    ensures event_mass(k,law,pick)==if one<k && pick(one) {1real} else {0real},
    decreases k,
{if k>0 {point_event((k-1) as nat,law,one,pick);}}

proof fn mix_column(k:nat,n:nat,w:spec_fn(nat)->real,rows:TerminalRows,node:Node,pick:spec_fn(nat)->bool)
    ensures avg(n,w,|j:nat|event_mass(k+1,rows(node.push(j)),pick))==
        avg(n,w,|j:nat|event_mass(k,rows(node.push(j)),pick))+
        if pick(k) {avg(n,w,|j:nat|(rows(node.push(j)))(k))} else {0real},
    decreases n,
{
    if n>0 {
        let j=(n-1) as nat;
        mix_column(k,j,w,rows,node,pick);
        let old=event_mass(k,rows(node.push(j)),pick);
        let add=if pick(k) {(rows(node.push(j)))(k)} else {0real};
        assert(event_mass(k+1,rows(node.push(j)),pick)==old+add);
        assert(w(j)*(old+add)==w(j)*old+w(j)*add) by(nonlinear_arith);
    }
}

proof fn branch_event(k:nat,n:nat,w:spec_fn(nat)->real,rows:TerminalRows,node:Node,pick:spec_fn(nat)->bool)
    requires forall|i:nat| i<k ==> #[trigger] (rows(node))(i)==avg(n,w,|j:nat|(rows(node.push(j)))(i)),
    ensures event_mass(k,rows(node),pick)==avg(n,w,|j:nat|event_mass(k,rows(node.push(j)),pick)),
    decreases k,
{
    if k>0 {
        let i=(k-1) as nat;
        branch_event(i,n,w,rows,node,pick);
        mix_column(i,n,w,rows,node,pick);
        assert((rows(node))(i)==avg(n,w,|j:nat|(rows(node.push(j)))(i)));
    } else {
        let f=|j:nat|event_mass(0,rows(node.push(j)),pick);
        finite_terms(n,|j:nat|w(j)*f(j),|j:nat|w(j)*0real);
        zero(n,w);
    }
}

proof fn row_test_rate<S,C,P,U,A>(world:j::World<S,C,P,U,A>,g:Game<P,U,A>,t:Tree<C>,s:S,
    h:j::History<P>,node:Node,d:nat,labels:Seq<j::History<P>>,index:spec_fn(j::History<P>)->nat,
    rows:TerminalRows,observer:Game<P,U,A>,pick:spec_fn(nat)->bool)
    requires terminal_rows(world,g,t,s,h,node,d,labels,index,rows),
        observer.env==g.env,observer.host==g.host,
        forall|v:j::History<P>| #[trigger] index(v)<labels.len() && labels[index(v) as int]==v ==>
            (observer.test)(v)==pick(index(v)),
    ensures rate(world,observer,t,s,h,node,d)==event_mass(labels.len(),rows(node),pick),
    decreases d,
{
    reveal_with_fuel(rates,2);
    let n=(t.arity)(node);
    if d==0 || n==0 || (g.env)(h).is_none() {
        point_event(labels.len(),rows(node),index(h),pick);
        assert(pick(index(h))==(observer.test)(h));
        assert(rate(world,observer,t,s,h,node,d)==if (observer.test)(h) {1real} else {0real});
    } else {
        let w=|j:nat|(t.mass)(node,j);
        let next=rates(world,observer,t,(d-1) as nat);
        let child=children(world,observer,t,next,s,h,node);
        let measured=|j:nat|event_mass(labels.len(),rows(node.push(j)),pick);
        assert forall|j:nat| j<n implies w(j)*#[trigger] child(j)==w(j)*measured(j) by {
            if w(j)!=0real {
                let out=j::advance(world,g.host,s,h,(g.env)(h).unwrap(),(t.coin)(node,j));
                row_test_rate(world,g,t,out.0,h.push(out.1),node.push(j),(d-1) as nat,labels,index,rows,observer,pick);
            }
        }
        branch_event(labels.len(),n,w,rows,node,pick);
        finite_terms(n,|j:nat|w(j)*child(j),|j:nat|w(j)*measured(j));
        assert(avg(n,w,child)==avg(n,w,measured));
        assert(rate(world,observer,t,s,h,node,d)==avg(n,w,child));
    }
}

pub proof fn stopped_table_rate<S,C,P,U,A>(world:j::World<S,C,P,U,A>,g:Game<P,U,A>,t:Tree<C>,s:S,
    h:j::History<P>,node:Node,d:nat,labels:Seq<j::History<P>>,index:spec_fn(j::History<P>)->nat,
    rows:TerminalRows)
    requires terminal_rows(world,g,t,s,h,node,d,labels,index,rows),
    ensures rate(world,g,t,s,h,node,d)==event_mass(labels.len(),rows(node),|i:nat|(g.test)(labels[i as int])),
{
    row_test_rate(world,g,t,s,h,node,d,labels,index,rows,g,|i:nat|(g.test)(labels[i as int]));
}
}

verus! {
// Only reached internal kernels affect the stopped law.
pub open spec fn reached_law<S,C,P,U,A>(world:j::World<S,C,P,U,A>,g:Game<P,U,A>,t:Tree<C>,s:S,
    h:j::History<P>,node:Node,d:nat)->bool decreases d {
    let n=(t.arity)(node);
    d>0 && n>0 && (g.env)(h).is_some() ==> {
        &&& sum(n,|j:nat|(t.mass)(node,j))==1real
        &&& forall|j:nat| j<n ==> 0real<=#[trigger] (t.mass)(node,j)
        &&& forall|j:nat| j<n && (t.mass)(node,j)>0real ==> {
            let out=j::advance(world,g.host,s,h,(g.env)(h).unwrap(),#[trigger] (t.coin)(node,j));
            reached_law(world,g,t,out.0,h.push(out.1),node.push(j),(d-1) as nat)
        }
    }
}

pub proof fn valid_reached<S,C,P,U,A>(world:j::World<S,C,P,U,A>,g:Game<P,U,A>,t:Tree<C>,s:S,
    h:j::History<P>,node:Node,d:nat)
    requires valid(t),
    ensures reached_law(world,g,t,s,h,node,d), decreases d,
{
    if d>0 && (t.arity)(node)>0 && (g.env)(h).is_some() {
        assert forall|j:nat| j<(t.arity)(node) && (t.mass)(node,j)>0real implies {
            let out=j::advance(world,g.host,s,h,(g.env)(h).unwrap(),#[trigger] (t.coin)(node,j));
            reached_law(world,g,t,out.0,h.push(out.1),node.push(j),(d-1) as nat)
        } by {
            let out=j::advance(world,g.host,s,h,(g.env)(h).unwrap(),(t.coin)(node,j));
            valid_reached(world,g,t,out.0,h.push(out.1),node.push(j),(d-1) as nat);
        }
    }
}

proof fn nonnegative_terms(n:nat,f:spec_fn(nat)->real)
    requires forall|j:nat| j<n ==> 0real<=#[trigger] f(j),
    ensures 0real<=sum(n,f), decreases n,
{if n>0 {nonnegative_terms((n-1) as nat,f);}}

pub proof fn stopped_table_law<S,C,P,U,A>(world:j::World<S,C,P,U,A>,g:Game<P,U,A>,t:Tree<C>,s:S,
    h:j::History<P>,node:Node,d:nat,labels:Seq<j::History<P>>,index:spec_fn(j::History<P>)->nat,
    rows:TerminalRows)
    requires terminal_rows(world,g,t,s,h,node,d,labels,index,rows),reached_law(world,g,t,s,h,node,d),
    ensures sum(labels.len(),rows(node))==1real,
        forall|i:nat| i<labels.len() ==> 0real<=#[trigger] (rows(node))(i),
    decreases d,
{
    let k=labels.len();
    let all=|_:nat|true;
    let n=(t.arity)(node);
    if d==0 || n==0 || (g.env)(h).is_none() {
        point_event(k,rows(node),index(h),all);
    } else {
        let w=|j:nat|(t.mass)(node,j);
        assert forall|j:nat| j<n && #[trigger] w(j)>0real implies {
            &&& event_mass(k,rows(node.push(j)),all)==1real
            &&& forall|i:nat| i<k ==> 0real<=#[trigger] (rows(node.push(j)))(i)
        } by {
            let out=j::advance(world,g.host,s,h,(g.env)(h).unwrap(),(t.coin)(node,j));
            stopped_table_law(world,g,t,out.0,h.push(out.1),node.push(j),(d-1) as nat,labels,index,rows);
            assert((|i:nat|if all(i) {(rows(node.push(j)))(i)} else {0real})=~=rows(node.push(j)));
        }
        branch_event(k,n,w,rows,node,all);
        let total=|j:nat|event_mass(k,rows(node.push(j)),all);
        assert forall|j:nat| j<n implies #[trigger] w(j)*total(j)==w(j) by {
            assert(w(j)>=0real);
            if w(j)>0real {assert(total(j)==1real);}

        }
        finite_terms(n,|j:nat|w(j)*total(j),w);
        assert(avg(n,w,total)==1real);
        assert forall|i:nat| i<k implies 0real<=#[trigger] (rows(node))(i) by {
            let col=|j:nat|(rows(node.push(j)))(i);
            assert forall|j:nat| j<n implies 0real<=#[trigger] w(j)*col(j) by {
                assert(w(j)>=0real);
                if w(j)>0real {
                    assert(w(j)*col(j)>=0real) by(nonlinear_arith) requires w(j)>=0real,col(j)>=0real;
                }
            }
            nonnegative_terms(n,|j:nat|w(j)*col(j));
            assert((rows(node))(i)==avg(n,w,col));
        }
    }
    assert((|i:nat|if all(i) {(rows(node))(i)} else {0real})=~=rows(node));
}
}

verus! {
// The second root branch has weight zero and an unnormalized successor.
// The first branch has weight one and stops. This witnesses strict weakening.
pub open spec fn unused_kernel()->Tree<bool> {
    Tree{arity:|p:Node|if p.len()==0 {2nat} else if p==seq![1nat] {1nat} else {0nat},
        mass:|p:Node,i:nat|if p.len()==0 && i==0 {1real} else {0real},
        coin:|_:Node,i:nat|i==1}
}
pub proof fn zero_branch_example<S,P,U,A>(world:j::World<S,bool,P,U,A>,g:Game<P,U,A>,s:S,h:j::History<P>)
    ensures !valid(unused_kernel()),reached_law(world,g,unused_kernel(),s,h,seq![],2),
{
    let t=unused_kernel();
    let root=Seq::<nat>::empty();
    let dead=seq![1nat];
    reveal_with_fuel(sum,3);
    reveal_with_fuel(reached_law,3);
    assert((t.arity)(dead)==1 && sum(1,|i:nat|(t.mass)(dead,i))==0real);
    assert(!valid(t));
    if (g.env)(h).is_some() {
        assert forall|i:nat| i<2 && (t.mass)(root,i)>0real implies {
            let out=j::advance(world,g.host,s,h,(g.env)(h).unwrap(),#[trigger] (t.coin)(root,i));
            reached_law(world,g,t,out.0,h.push(out.1),root.push(i),1)
        } by {
            assert(i==0);
            assert(root.push(i)[0]==i && dead[0]==1nat);
            assert(root.push(i)!=dead);
        }
    }
}
}

verus! {
// Normalized real-valued row masses, including arbitrary finite tree kernels.
pub open spec fn common_total(n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real)->real {
    sum(n,|i:nat|shared_mass(p(i),q(i)))
}
pub proof fn test_extreme(n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,pick:spec_fn(nat)->bool)
    ensures event_mass(n,p,pick)-event_mass(n,q,pick)<=sum(n,p)-common_total(n,p,q),
        event_mass(n,q,pick)-event_mass(n,p,pick)<=sum(n,q)-common_total(n,p,q),
        event_mass(n,p,|i:nat|p(i)>q(i))-event_mass(n,q,|i:nat|p(i)>q(i))==sum(n,p)-common_total(n,p,q),
    decreases n,
{if n>0 {test_extreme((n-1) as nat,p,q,pick);}}

pub open spec fn best_stopped<P,U,A>(g:Game<P,U,A>,index:spec_fn(j::History<P>)->nat,
    p:spec_fn(nat)->real,q:spec_fn(nat)->real)->Game<P,U,A> {
    Game{env:g.env,host:g.host,test:|h:j::History<P>|p(index(h))>q(index(h))}
}

pub proof fn exact_stopped_gap<S,R,C,D,P,U,A>(l:j::World<S,C,P,U,A>,r:j::World<R,D,P,U,A>,
    g:Game<P,U,A>,lt:Tree<C>,rt:Tree<D>,ls:S,rs:R,lh:j::History<P>,rh:j::History<P>,
    d:nat,labels:Seq<j::History<P>>,index:spec_fn(j::History<P>)->nat,left:TerminalRows,right:TerminalRows)
    requires terminal_rows(l,g,lt,ls,lh,seq![],d,labels,index,left),
        terminal_rows(r,g,rt,rs,rh,seq![],d,labels,index,right),
        reached_law(l,g,lt,ls,lh,seq![],d),reached_law(r,g,rt,rs,rh,seq![],d),
    ensures ({
        let root=Seq::<nat>::empty();
        let cost=1real-common_total(labels.len(),left(root),right(root));
        let best=best_stopped(g,index,left(root),right(root));
        let gap=rate(l,g,lt,ls,lh,root,d)-rate(r,g,rt,rs,rh,root,d);
        &&& -cost<=gap<=cost
        &&& rate(l,best,lt,ls,lh,root,d)-rate(r,best,rt,rs,rh,root,d)==cost
    }),
{
    let root=Seq::<nat>::empty();let p=left(root);let q=right(root);
    let best=best_stopped(g,index,p,q);
    let pick=|i:nat|p(i)>q(i);
    stopped_table_law(l,g,lt,ls,lh,root,d,labels,index,left);
    stopped_table_law(r,g,rt,rs,rh,root,d,labels,index,right);
    stopped_table_rate(l,g,lt,ls,lh,root,d,labels,index,left);
    stopped_table_rate(r,g,rt,rs,rh,root,d,labels,index,right);
    row_test_rate(l,g,lt,ls,lh,root,d,labels,index,left,best,pick);
    row_test_rate(r,g,rt,rs,rh,root,d,labels,index,right,best,pick);
    test_extreme(labels.len(),p,q,|i:nat|(g.test)(labels[i as int]));
}
}

verus! {
// Aggregate hidden startup states before choosing one test on observable histories.
pub open spec fn marginal_rows(n:nat,w:spec_fn(nat)->real,table:HistoryLaw)->TerminalRows {
    |node:Node| if node.len()==0 {
        |k:nat|avg(n,w,|j:nat|table(j,k))
    } else { |k:nat|table(node[0],k) }
}
pub proof fn marginal_event(n:nat,w:spec_fn(nat)->real,table:HistoryLaw,k:nat,pick:spec_fn(nat)->bool)
    ensures ({
        let row=marginal_rows(n,w,table)(seq![]);
        event_mass(k,row,pick)==avg(n,w,|j:nat|event_rate(k,table,j,pick))
    }),
{
    let root=Seq::<nat>::empty();let rows=marginal_rows(n,w,table);
    assert forall|i:nat| i<k implies #[trigger] (rows(root))(i)==avg(n,w,|j:nat|(rows(root.push(j)))(i)) by {
        assert((|j:nat|(rows(root.push(j)))(i))=~=(|j:nat|table(j,i))) by {
            assert forall|j:nat| #[trigger] (rows(root.push(j)))(i)==table(j,i) by {assert(root.push(j)[0]==j);}
        }
    }
    branch_event(k,n,w,rows,root,pick);
    let f=|j:nat|event_mass(k,rows(root.push(j)),pick);
    let g=|j:nat|event_rate(k,table,j,pick);
    assert forall|j:nat| j<n implies #[trigger] f(j)==g(j) by {
        assert(root.push(j)[0]==j);
        assert((|i:nat|table(j,i))=~=rows(root.push(j)));
    }
    finite_terms(n,|j:nat|w(j)*f(j),|j:nat|w(j)*g(j));
}

proof fn marginal_total(n:nat,w:spec_fn(nat)->real,table:HistoryLaw,k:nat)
    requires sum(n,w)==1real,forall|j:nat| j<n ==> #[trigger] history_total(k,table,j)==1real,
    ensures sum(k,marginal_rows(n,w,table)(seq![]))==1real,
{
    let all=|_:nat|true;let row=marginal_rows(n,w,table)(seq![]);
    marginal_event(n,w,table,k,all);
    assert((|i:nat|if all(i) {row(i)} else {0real})=~=row);
    let g=|j:nat|event_rate(k,table,j,all);
    assert forall|j:nat| j<n implies w(j)*#[trigger] g(j)==w(j) by {
        assert(history_total(k,table,j)==1real);
        let r=|i:nat|table(j,i);
        assert((|i:nat|if all(i) {r(i)} else {0real})=~=r);
        assert(event_mass(k,r,all)==sum(k,r));
        assert(g(j)==1real);
    }
    finite_terms(n,|j:nat|w(j)*g(j),w);
}

pub proof fn exact_marginal_gap(a:nat,b:nat,k:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    left:HistoryLaw,right:HistoryLaw,pick:spec_fn(nat)->bool)
    requires sum(a,p)==1real,sum(b,q)==1real,
        forall|j:nat| j<a ==> #[trigger] history_total(k,left,j)==1real,
        forall|j:nat| j<b ==> #[trigger] history_total(k,right,j)==1real,
    ensures ({
        let l=marginal_rows(a,p,left)(seq![]);let r=marginal_rows(b,q,right)(seq![]);
        let best=|i:nat|l(i)>r(i);
        let cost=1real-common_total(k,l,r);
        let gap=|t:spec_fn(nat)->bool|avg(a,p,|j:nat|event_rate(k,left,j,t))
            -avg(b,q,|j:nat|event_rate(k,right,j,t));
        &&& -cost<=gap(pick)<=cost
        &&& gap(best)==cost
    }),
{
    let l=marginal_rows(a,p,left)(seq![]);let r=marginal_rows(b,q,right)(seq![]);
    let best=|i:nat|l(i)>r(i);
    marginal_total(a,p,left,k);marginal_total(b,q,right,k);
    marginal_event(a,p,left,k,pick);marginal_event(b,q,right,k,pick);
    marginal_event(a,p,left,k,best);marginal_event(b,q,right,k,best);
    test_extreme(k,l,r,pick);
}
}

verus! {
// Normalization restricts both an event and its complement simultaneously.
pub open spec fn event_upper(n:nat,lo:spec_fn(nat)->real,hi:spec_fn(nat)->real,t:spec_fn(nat)->bool)->real {
    shared_mass(event_mass(n,hi,t),1real-event_mass(n,lo,|i:nat|!t(i)))
}
pub open spec fn event_lower(n:nat,lo:spec_fn(nat)->real,hi:spec_fn(nat)->real,t:spec_fn(nat)->bool)->real {
    1real-event_upper(n,lo,hi,|i:nat|!t(i))
}

proof fn partition_bounds(n:nat,p:spec_fn(nat)->real,lo:spec_fn(nat)->real,hi:spec_fn(nat)->real,t:spec_fn(nat)->bool)
    requires forall|i:nat| i<n ==> lo(i)<=#[trigger] p(i)<=hi(i),
    ensures event_mass(n,lo,t)<=event_mass(n,p,t)<=event_mass(n,hi,t),
        event_mass(n,lo,|i:nat|!t(i))<=event_mass(n,p,|i:nat|!t(i))<=event_mass(n,hi,|i:nat|!t(i)),
        sum(n,p)==event_mass(n,p,t)+event_mass(n,p,|i:nat|!t(i)),
    decreases n,
{if n>0 {partition_bounds((n-1) as nat,p,lo,hi,t);}}

pub proof fn interval_event(n:nat,p:spec_fn(nat)->real,lo:spec_fn(nat)->real,hi:spec_fn(nat)->real,t:spec_fn(nat)->bool)
    requires sum(n,p)==1real,forall|i:nat| i<n ==> lo(i)<=#[trigger] p(i)<=hi(i),
    ensures event_lower(n,lo,hi,t)<=event_mass(n,p,t)<=event_upper(n,lo,hi,t),
{
    partition_bounds(n,p,lo,hi,t);
    let no=|i:nat|!t(i);
    assert((|i:nat|!no(i))=~=t);
    assert(event_mass(n,p,t)<=event_upper(n,lo,hi,t));
    partition_bounds(n,p,lo,hi,no);
    assert(event_mass(n,p,no)<=event_upper(n,lo,hi,no));
}

pub open spec fn capacity(n:nat,lo:spec_fn(nat)->real,hi:spec_fn(nat)->real,t:spec_fn(nat)->bool)->real {
    event_mass(n,hi,t)-event_mass(n,lo,t)
}
pub open spec fn filled(n:nat,lo:spec_fn(nat)->real,hi:spec_fn(nat)->real,t:spec_fn(nat)->bool,extra:real)->real {
    shared_mass(extra,capacity(n,lo,hi,t))
}
// Fill the selected histories first, then spend the remainder on the complement.
pub open spec fn interval_witness(n:nat,lo:spec_fn(nat)->real,hi:spec_fn(nat)->real,t:spec_fn(nat)->bool)
    ->spec_fn(nat)->real {
    let extra=1real-sum(n,lo);
    let first=filled(n,lo,hi,t,extra);
    |i:nat| {
        let side=if t(i) {t} else {|k:nat|!t(k)};
        let room=if t(i) {extra} else {extra-first};
        lo(i)+filled(i+1,lo,hi,side,room)-filled(i,lo,hi,side,room)
    }
}

proof fn fill_prefix(n:nat,k:nat,lo:spec_fn(nat)->real,hi:spec_fn(nat)->real,t:spec_fn(nat)->bool)
    requires k<=n,sum(n,lo)<=1real,forall|i:nat| i<n ==> 0real<=#[trigger] lo(i)<=hi(i),
    ensures ({
        let w=interval_witness(n,lo,hi,t);
        let extra=1real-sum(n,lo);let first=filled(n,lo,hi,t,extra);let no=|i:nat|!t(i);
        &&& 0real<=capacity(k,lo,hi,t) && 0real<=capacity(k,lo,hi,no)
        &&& forall|i:nat| i<k ==> lo(i)<=#[trigger] w(i)<=hi(i)
        &&& event_mass(k,w,t)==event_mass(k,lo,t)+filled(k,lo,hi,t,extra)
        &&& event_mass(k,w,no)==event_mass(k,lo,no)+filled(k,lo,hi,no,extra-first)
    }),
    decreases k,
{
    if k>0 {
        let i=(k-1) as nat;
        fill_prefix(n,i,lo,hi,t);
        let w=interval_witness(n,lo,hi,t);
        assert(lo(i)<=w(i)<=hi(i));
    }
}

pub proof fn attainable_upper(n:nat,lo:spec_fn(nat)->real,hi:spec_fn(nat)->real,t:spec_fn(nat)->bool)
    requires sum(n,lo)<=1real<=sum(n,hi),forall|i:nat| i<n ==> 0real<=#[trigger] lo(i)<=hi(i),
    ensures ({
        let w=interval_witness(n,lo,hi,t);
        &&& sum(n,w)==1real
        &&& forall|i:nat| i<n ==> lo(i)<=#[trigger] w(i)<=hi(i)
        &&& event_mass(n,w,t)==event_upper(n,lo,hi,t)
    }),
{
    let w=interval_witness(n,lo,hi,t);let no=|i:nat|!t(i);
    fill_prefix(n,n,lo,hi,t);
    partition_bounds(n,lo,lo,hi,t);partition_bounds(n,hi,lo,hi,t);
    partition_bounds(n,w,lo,hi,t);
    let extra=1real-sum(n,lo);let first=filled(n,lo,hi,t,extra);
    assert(extra-first<=capacity(n,lo,hi,no));
}
}

verus! {
pub open spec fn interval_certificate(n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    pl:spec_fn(nat)->real,pu:spec_fn(nat)->real,ql:spec_fn(nat)->real,qu:spec_fn(nat)->real,limit:real)->bool {
    &&& forall|i:nat| i<n ==> pl(i)<=#[trigger] p(i)<=pu(i)
    &&& forall|i:nat| i<n ==> ql(i)<=#[trigger] q(i)<=qu(i)
    &&& forall|t:spec_fn(nat)->bool| #[trigger] event_upper(n,pl,pu,t)-event_lower(n,ql,qu,t)<=limit
}

pub proof fn interval_cost(n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    pl:spec_fn(nat)->real,pu:spec_fn(nat)->real,ql:spec_fn(nat)->real,qu:spec_fn(nat)->real,limit:real)
    requires sum(n,p)==1real,sum(n,q)==1real,interval_certificate(n,p,q,pl,pu,ql,qu,limit),
    ensures 1real-common_total(n,p,q)<=limit,
{
    let best=|i:nat|p(i)>q(i);
    test_extreme(n,p,q,best);
    interval_event(n,p,pl,pu,best);interval_event(n,q,ql,qu,best);
    assert(event_upper(n,pl,pu,best)-event_lower(n,ql,qu,best)<=limit);
}

pub proof fn sharp_interval_event(n:nat,pl:spec_fn(nat)->real,pu:spec_fn(nat)->real,
    ql:spec_fn(nat)->real,qu:spec_fn(nat)->real,t:spec_fn(nat)->bool)
    requires sum(n,pl)<=1real<=sum(n,pu),sum(n,ql)<=1real<=sum(n,qu),
        forall|i:nat| i<n ==> 0real<=#[trigger] pl(i)<=pu(i),
        forall|i:nat| i<n ==> 0real<=#[trigger] ql(i)<=qu(i),
    ensures ({
        let p=interval_witness(n,pl,pu,t);let q=interval_witness(n,ql,qu,|i:nat|!t(i));
        &&& sum(n,p)==1real && sum(n,q)==1real
        &&& forall|i:nat| i<n ==> pl(i)<=#[trigger] p(i)<=pu(i) && ql(i)<=q(i)<=qu(i)
        &&& event_mass(n,p,t)-event_mass(n,q,t)==event_upper(n,pl,pu,t)-event_lower(n,ql,qu,t)
    }),
{
    attainable_upper(n,pl,pu,t);attainable_upper(n,ql,qu,|i:nat|!t(i));
    let q=interval_witness(n,ql,qu,|i:nat|!t(i));
    partition_bounds(n,q,ql,qu,t);
}

pub proof fn shared_ceiling(n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,hi:spec_fn(nat)->real)
    requires forall|i:nat| i<n ==> p(i)<=#[trigger] hi(i) && q(i)<=hi(i),
    ensures sum(n,p)+sum(n,q)-common_total(n,p,q)<=sum(n,hi),
    decreases n,
{if n>0 {shared_ceiling((n-1) as nat,p,q,hi);}}
}

verus! {
// Index the named complete histories first. Reserve separate possible
// observations for the two arms' remaining probability.
pub open spec fn separate_tail(k:nat,p:spec_fn(nat)->real,left:bool)->spec_fn(nat)->real {
    |i:nat|if i<k {p(i)} else if i==(if left {k} else {k+1}) {1real-sum(k,p)} else {0real}
}

pub proof fn prefix_mass(k:nat,n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real)
    requires k<=n,forall|i:nat| i<n ==> 0real<=#[trigger] p(i) && 0real<=q(i),
    ensures sum(k,p)<=sum(n,p),sum(k,q)<=sum(n,q),common_total(k,p,q)<=common_total(n,p,q),
    decreases n,
{if n>k {let i=(n-1) as nat;assert(p(i)>=0real && q(i)>=0real);prefix_mass(k,i,p,q);}}

pub proof fn open_support_cost(k:nat,n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real)
    requires k<=n,sum(n,p)==1real,sum(n,q)==1real,
        forall|i:nat| i<n ==> 0real<=#[trigger] p(i) && 0real<=q(i),
    ensures ({
        let l=separate_tail(k,p,true);let r=separate_tail(k,q,false);
        &&& sum(k+2,l)==1real && sum(k+2,r)==1real
        &&& common_total(k+2,l,r)==common_total(k,p,q)
        &&& 1real-common_total(n,p,q)<=1real-common_total(k+2,l,r)
    }),
{
    let l=separate_tail(k,p,true);let r=separate_tail(k,q,false);
    prefix_mass(k,n,p,q);
    finite_terms(k,l,p);finite_terms(k,r,q);
    finite_terms(k,|i:nat|shared_mass(l(i),r(i)),|i:nat|shared_mass(p(i),q(i)));
    reveal_with_fuel(sum,3);
}

pub proof fn open_interval_cost(k:nat,n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    pl:spec_fn(nat)->real,pu:spec_fn(nat)->real,ql:spec_fn(nat)->real,qu:spec_fn(nat)->real,limit:real)
    requires k<=n,sum(n,p)==1real,sum(n,q)==1real,
        forall|i:nat| i<n ==> 0real<=#[trigger] p(i) && 0real<=q(i),
        interval_certificate(k+2,separate_tail(k,p,true),separate_tail(k,q,false),pl,pu,ql,qu,limit),
    ensures 1real-common_total(n,p,q)<=limit,
{
    open_support_cost(k,n,p,q);
    interval_cost(k+2,separate_tail(k,p,true),separate_tail(k,q,false),pl,pu,ql,qu,limit);
}
}

verus! {
// In each attempted pair true means unequal complete observations (or an
// inconclusive comparison counted against the certificate).
pub open spec fn binomial_cdf(n:nat,k:int,p:real)->real decreases n {
    if k<0 {0real} else if n==0 {1real} else {
        (1real-p)*binomial_cdf((n-1) as nat,k,p)+p*binomial_cdf((n-1) as nat,k-1,p)
    }
}

proof fn cdf_order(n:nat,k:int,p:real)
    requires 0real<=p<=1real,
    ensures 0real<=binomial_cdf(n,k-1,p)<=binomial_cdf(n,k,p)<=1real, decreases n,
{
    if n>0 && k>=0 {
        let prev=(n-1) as nat;
        cdf_order(prev,k,p);cdf_order(prev,k-1,p);
        let x=binomial_cdf(prev,k,p);let y=binomial_cdf(prev,k-1,p);let z=binomial_cdf(prev,k-2,p);
        assert(0real<=(1real-p)*y+p*z<=(1real-p)*x+p*y<=1real) by(nonlinear_arith)
            requires 0real<=p<=1real,0real<=z<=y<=x<=1real;
    }
}

pub open spec fn sample_law(t:Tree<bool>,node:Node,n:nat,p:real)->bool decreases n {
    n>0 ==> {
        let a=(t.arity)(node);
        &&& sum(a,|j:nat|(t.mass)(node,j))==1real
        &&& forall|j:nat| j<a ==> 0real<=#[trigger] (t.mass)(node,j)
        &&& event_mass(a,|j:nat|(t.mass)(node,j),|j:nat|(t.coin)(node,j))>=p
        &&& forall|j:nat| j<a && #[trigger] (t.mass)(node,j)>0real ==>
            sample_law(t,node.push(j),(n-1) as nat,p)
    }
}
pub open spec fn audit_tails(t:Tree<bool>,n:nat)->spec_fn(Node,int)->real decreases n {
    if n==0 {|_:Node,k:int|if k<0 {0real} else {1real}} else {
        let next=audit_tails(t,(n-1) as nat);
        |node:Node,k:int|if k<0 {0real} else {avg((t.arity)(node),|j:nat|(t.mass)(node,j),
            |j:nat|next(node.push(j),if (t.coin)(node,j) {k-1} else {k}))}
    }
}
pub open spec fn mismatch_tail(t:Tree<bool>,node:Node,n:nat,k:int)->real {
    audit_tails(t,n)(node,k)
}

proof fn two_rewards(a:nat,w:spec_fn(nat)->real,bad:spec_fn(nat)->bool,x:spec_fn(nat)->real,g:real,b:real)
    requires forall|j:nat| j<a ==> 0real<=#[trigger] w(j) && (w(j)>0real ==> x(j)<=if bad(j) {b} else {g}),
    ensures avg(a,w,x)<=(sum(a,w)-event_mass(a,w,bad))*g+event_mass(a,w,bad)*b,
    decreases a,
{
    if a>0 {
        let j=(a-1) as nat;
        two_rewards(j,w,bad,x,g,b);
        assert(sum(a,w)==sum(j,w)+w(j));
        assert(avg(a,w,x)==avg(j,w,x)+w(j)*x(j));
        assert(event_mass(a,w,bad)==event_mass(j,w,bad)+(if bad(j) {w(j)} else {0real}));
        let old=sum(j,w);let used=event_mass(j,w,bad);
        let add=if bad(j) {w(j)} else {0real};
        assert((old-used)*g+used*b+w(j)*x(j)<=(old+w(j)-(used+add))*g+(used+add)*b) by(nonlinear_arith)
            requires w(j)>=0real,w(j)==0real || x(j)<=if bad(j) {b} else {g},add==if bad(j) {w(j)} else {0real};
    } else {assert(0real*g+0real*b==0real) by(nonlinear_arith); }
}

#[verifier::auto_ext_equal(assert, ensures)]
pub proof fn paired_sample_tail(t:Tree<bool>,node:Node,n:nat,k:int,p:real)
    requires 0real<=p<=1real,sample_law(t,node,n,p),
    ensures mismatch_tail(t,node,n,k)<=binomial_cdf(n,k,p),
    decreases n,
{
    reveal_with_fuel(audit_tails,2);
    if n>0 && k>=0 {
        let a=(t.arity)(node);let prev=(n-1) as nat;
        let w=|j:nat|(t.mass)(node,j);let bad=|j:nat|(t.coin)(node,j);
        let x=|j:nat|mismatch_tail(t,node.push(j),prev,if bad(j) {k-1} else {k});
        let g=binomial_cdf(prev,k,p);let b=binomial_cdf(prev,k-1,p);
        assert forall|j:nat| j<a implies 0real<=#[trigger] w(j) && (w(j)>0real ==> x(j)<=if bad(j) {b} else {g}) by {
            if w(j)>0real {paired_sample_tail(t,node.push(j),prev,if bad(j) {k-1} else {k},p);}
        }
        assert(x =~= (|j:nat|audit_tails(t,prev)(node.push(j),if (t.coin)(node,j) {k-1} else {k})));
        assert(mismatch_tail(t,node,n,k)==avg(a,w,x));
        assert(binomial_cdf(n,k,p)==(1real-p)*g+p*b);
        two_rewards(a,w,bad,x,g,b);
        cdf_order(prev,k,p);
        let mass=event_mass(a,w,bad);
        assert((1real-mass)*g+mass*b<=(1real-p)*g+p*b) by(nonlinear_arith)
            requires mass>=p,b<=g;
    }
}

// A confirmed equal pair consumes mass from the same complete-history bin
// in both arms. Inconclusive comparisons may always be marked bad.
pub(crate) proof fn sum_order(m:nat,f:spec_fn(nat)->real,g:spec_fn(nat)->real)
    requires forall|j:nat| j<m ==> #[trigger] f(j)<=g(j),
    ensures sum(m,f)<=sum(m,g), decreases m,
{if m>0 {sum_order((m-1) as nat,f,g);}}

pub proof fn tv_range(n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real)
    requires forall|i:nat| i<n ==> 0real<=#[trigger] p(i) && 0real<=q(i),
    ensures 0real<=common_total(n,p,q)<=sum(n,p), decreases n,
{if n>0 {tv_range((n-1) as nat,p,q);}}

#[verifier::auto_ext_equal(assert, ensures)]
pub proof fn pair_mismatch_bound(n:nat,m:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    w:spec_fn(nat)->real,l:spec_fn(nat)->nat,r:spec_fn(nat)->nat,bad:spec_fn(nat)->bool)
    requires sum(m,w)==1real,
        forall|j:nat| j<m ==> 0real<=#[trigger] w(j) && (!bad(j) ==> l(j)==r(j) && l(j)<n),
        forall|i:nat| i<n ==> 0real<=#[trigger] p(i) && 0real<=q(i) &&
            projected_mass(m,w,l,i)<=p(i) && projected_mass(m,w,r,i)<=q(i),
    ensures 1real-common_total(n,p,q)<=event_mass(m,w,bad),
{
    let z=|_:nat|0real;
    startup_coupling(n,m,p,q,z,w,l,r);
    assert((|i:nat|shared_mass(p(i),q(i))*(1real-z(i))) =~= (|i:nat|shared_mass(p(i),q(i)))) by {
        assert forall|i:nat| #[trigger] shared_mass(p(i),q(i))*(1real-z(i))==shared_mass(p(i),q(i)) by {
            let a=shared_mass(p(i),q(i));assert(a*1real==a) by(nonlinear_arith);
        }
    }
    let credit=|j:nat|if l(j)<n && l(j)==r(j) {w(j)*(1real-z(l(j)))} else {0real};
    let equal=|j:nat|if !bad(j) {w(j)} else {0real};
    assert forall|j:nat| j<m implies #[trigger] equal(j)<=credit(j) by {assert(w(j)*1real==w(j)) by(nonlinear_arith);}
    sum_order(m,equal,credit);
    assert(equal =~= (|j:nat|if (!bad(j)) {w(j)} else {0real}));
    partition_bounds(m,w,w,w,bad);
    assert((|j:nat|if (|i:nat|!bad(i))(j) {w(j)} else {0real}) =~= equal);
    assert(sum(m,equal)==event_mass(m,w,|i:nat|!bad(i)));
    assert(sum(m,credit)==coupled_credit(n,m,w,l,r,z));
    assert(retained(n,p,q,z)==common_total(n,p,q));
    assert(sum(m,w)==event_mass(m,w,bad)+sum(m,equal));
}
}

verus! {
// Each audit node may choose a different pairing of the same two laws.
// Only confirmed matches need a history index with available mass in both arms.
pub open spec fn pair_budget(m:nat,n:nat,w:spec_fn(nat)->real,bad:spec_fn(nat)->bool,
    p:spec_fn(nat)->real,q:spec_fn(nat)->real,l:spec_fn(nat)->nat,r:spec_fn(nat)->nat)->bool {
    (forall|j:nat| j<m ==> 0real<=#[trigger] w(j) && (!bad(j) ==> l(j)==r(j) && l(j)<n)) &&
            (forall|i:nat| i<n ==> #[trigger] projected_mass(m,w,l,i)<=p(i) && projected_mass(m,w,r,i)<=q(i))
}
pub open spec fn audit_pairs(t:Tree<bool>,node:Node,trials:nat,n:nat,
    p:spec_fn(nat)->real,q:spec_fn(nat)->real)->bool decreases trials {
    trials>0 ==> {
        let m=(t.arity)(node);let w=|j:nat|(t.mass)(node,j);let bad=|j:nat|(t.coin)(node,j);
        &&& sum(m,w)==1real
        &&& exists|l:spec_fn(nat)->nat,r:spec_fn(nat)->nat|
            #[trigger] pair_budget(m,n,w,bad,p,q,l,r)
        &&& forall|j:nat| j<m && #[trigger] (t.mass)(node,j)>0real ==> audit_pairs(t,node.push(j),(trials-1) as nat,n,p,q)
    }
}
#[verifier::auto_ext_equal(assert, ensures)]
pub proof fn audit_law(t:Tree<bool>,node:Node,trials:nat,n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real)
    requires audit_pairs(t,node,trials,n,p,q),forall|i:nat| i<n ==> 0real<=#[trigger] p(i) && 0real<=q(i),
    ensures sample_law(t,node,trials,1real-common_total(n,p,q)), decreases trials,
{
    if trials>0 {
        let m=(t.arity)(node);let w=|j:nat|(t.mass)(node,j);let bad=|j:nat|(t.coin)(node,j);
        let (l,r)=choose|l:spec_fn(nat)->nat,r:spec_fn(nat)->nat|
            #[trigger] pair_budget(m,n,w,bad,p,q,l,r);
        pair_mismatch_bound(n,m,p,q,w,l,r,bad);
        assert forall|j:nat| j<m implies 0real<=#[trigger] (t.mass)(node,j) by {assert(w(j)>=0real);}

        assert forall|j:nat| j<m && #[trigger] (t.mass)(node,j)>0real implies
            sample_law(t,node.push(j),(trials-1) as nat,1real-common_total(n,p,q)) by {
            audit_law(t,node.push(j),(trials-1) as nat,n,p,q);
        }
    }
}
}

verus! {
// Only probability increases in the audit can inflate its credited matches.
pub open spec fn increase(a:real,b:real)->real {if a>b {a-b} else {0real}}
pub open spec fn excess(n:nat,a:spec_fn(nat)->real,b:spec_fn(nat)->real)->real {
    sum(n,|i:nat|increase(a(i),b(i)))
}
proof fn overlap_increase(n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    a:spec_fn(nat)->real,b:spec_fn(nat)->real)
    ensures common_total(n,a,b)<=common_total(n,p,q)+excess(n,a,p)+excess(n,b,q),
    decreases n,
{if n>0 {overlap_increase((n-1) as nat,p,q,a,b);}}

pub open spec fn approximate_pair(t:Tree<bool>,node:Node,n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    delta:real,a:spec_fn(nat)->real,b:spec_fn(nat)->real,l:spec_fn(nat)->nat,r:spec_fn(nat)->nat)->bool {
    let m=(t.arity)(node);let w=|j:nat|(t.mass)(node,j);let bad=|j:nat|(t.coin)(node,j);
    &&& pair_budget(m,n,w,bad,a,b,l,r)
    &&& forall|i:nat| i<n ==> 0real<=#[trigger] a(i) && 0real<=b(i)
    &&& excess(n,a,p)+excess(n,b,q)<=delta
}
pub open spec fn approximate_audit(t:Tree<bool>,node:Node,trials:nat,n:nat,p:spec_fn(nat)->real,
    q:spec_fn(nat)->real,delta:real)->bool decreases trials {
    trials>0 ==> {
        &&& sum((t.arity)(node),|j:nat|(t.mass)(node,j))==1real
        &&& exists|a:spec_fn(nat)->real,b:spec_fn(nat)->real,l:spec_fn(nat)->nat,r:spec_fn(nat)->nat|
            #[trigger] approximate_pair(t,node,n,p,q,delta,a,b,l,r)
        &&& forall|j:nat| j<(t.arity)(node) && #[trigger] (t.mass)(node,j)>0real ==>
            approximate_audit(t,node.push(j),(trials-1) as nat,n,p,q,delta)
    }
}
#[verifier::auto_ext_equal(assert, ensures)]
pub proof fn approximate_audit_law(t:Tree<bool>,node:Node,trials:nat,n:nat,p:spec_fn(nat)->real,
    q:spec_fn(nat)->real,delta:real,threshold:real)
    requires approximate_audit(t,node,trials,n,p,q,delta), threshold<=1real-common_total(n,p,q)-delta,
    ensures sample_law(t,node,trials,threshold), decreases trials,
{
    if trials>0 {
        let m=(t.arity)(node);let w=|j:nat|(t.mass)(node,j);let bad=|j:nat|(t.coin)(node,j);
        let (a,b,l,r)=choose|a:spec_fn(nat)->real,b:spec_fn(nat)->real,l:spec_fn(nat)->nat,r:spec_fn(nat)->nat|
            #[trigger] approximate_pair(t,node,n,p,q,delta,a,b,l,r);
        pair_mismatch_bound(n,m,a,b,w,l,r,bad);
        overlap_increase(n,p,q,a,b);
        assert forall|j:nat| j<m implies 0real<=#[trigger] (t.mass)(node,j) by {assert(w(j)>=0real);}
        assert forall|j:nat| j<m && #[trigger] (t.mass)(node,j)>0real implies
            sample_law(t,node.push(j),(trials-1) as nat,threshold) by {
            approximate_audit_law(t,node.push(j),(trials-1) as nat,n,p,q,delta,threshold);
        }
    }
}
}

verus! {
proof fn excess_identity(n:nat,a:spec_fn(nat)->real,p:spec_fn(nat)->real)
    ensures excess(n,a,p)==sum(n,a)-common_total(n,a,p), decreases n,
{if n>0 {excess_identity((n-1) as nat,a,p);}}

// Couple one instrumented arm to its original. A discrepancy budget for
// full histories supplies that arm's one-sided excess in approximate_pair.
pub proof fn coupled_audit_error(n:nat,m:nat,a:spec_fn(nat)->real,p:spec_fn(nat)->real,
    w:spec_fn(nat)->real,l:spec_fn(nat)->nat,r:spec_fn(nat)->nat,bad:spec_fn(nat)->bool)
    requires sum(n,a)==1real,sum(m,w)==1real,pair_budget(m,n,w,bad,a,p,l,r),
        forall|i:nat| i<n ==> 0real<=#[trigger] a(i) && 0real<=p(i),
    ensures excess(n,a,p)<=event_mass(m,w,bad),
{
    pair_mismatch_bound(n,m,a,p,w,l,r,bad);
    excess_identity(n,a,p);
}

// Both audit arms always return bin zero. Moving d original probability
// on the right to that bin can conceal exactly d distinguishing advantage.
pub proof fn concealed_gap(d:real)
    requires 0real<=d<=1real,
    ensures ({
        let a=|i:nat|if i==0 {1real} else {0real};
        let q=|i:nat|if i==0 {1real-d} else {d};
        &&& 1real-common_total(2,a,q)==d
        &&& excess(2,a,a)+excess(2,a,q)==d
        &&& 1real-common_total(2,a,a)==0real
    }),
{reveal_with_fuel(sum,3);}
}

verus! {
// A node spends joint mass only on equal observations. The unused mass
// and each matched continuation's remaining risk pay for this move.
pub struct MatchEdge {pub left:nat,pub right:nat,pub mass:real,pub next:real}
type Continuations<S,R> = spec_fn(S,R,Node,Node,real)->bool;
pub open spec fn move_credit<S,R,C,D,P,U,A>(l:j::World<S,C,P,U,A>,r:j::World<R,D,P,U,A>,
    lt:Tree<C>,rt:Tree<D>,s:S,v:R,i:Node,j:Node,u:U,a:A,limit:real,
    next:Continuations<S,R>,edges:Seq<MatchEdge>)->bool {
    let m=edges.len();let w=|k:nat|edges[k as int].mass;
    let li=|k:nat|edges[k as int].left;let ri=|k:nat|edges[k as int].right;
    &&& forall|k:nat| k<(lt.arity)(i) ==> projected_mass(m,w,li,k)<=#[trigger] (lt.mass)(i,k)
    &&& forall|k:nat| k<(rt.arity)(j) ==> projected_mass(m,w,ri,k)<=#[trigger] (rt.mass)(j,k)
    &&& forall|k:nat| k<m ==> {
        let e=#[trigger] edges[k as int];
        let x=l(s,u,a,(lt.coin)(i,e.left));let y=r(v,u,a,(rt.coin)(j,e.right));
        &&& e.mass>=0real && e.left<(lt.arity)(i) && e.right<(rt.arity)(j)
        &&& e.mass>0real ==> {
            &&& x.1==y.1 && x.2==y.2
            &&& next(x.0,y.0,i.push(e.left),j.push(e.right),e.next)
        }
    }
    &&& 1real-avg(m,w,|k:nat|1real-edges[k as int].next)<=limit
}
pub open spec fn strategy_certificate<S,R,C,D,P,U,A>(l:j::World<S,C,P,U,A>,r:j::World<R,D,P,U,A>,
    lt:Tree<C>,rt:Tree<D>,allow:spec_fn(U,A)->bool,d:nat)->Continuations<S,R> decreases d {
    if d==0 {|_s:S,_v:R,_i:Node,_j:Node,limit:real|limit>=0real} else {
        let next=strategy_certificate(l,r,lt,rt,allow,(d-1) as nat);
        |s:S,v:R,i:Node,j:Node,limit:real| limit>=0real && (limit>=1real ||
            ((lt.arity)(i)==0 && (rt.arity)(j)==0) ||
            ((lt.arity)(i)>0 && (rt.arity)(j)>0 &&
             forall|u:U,a:A| #[trigger] allow(u,a) ==> exists|edges:Seq<MatchEdge>|
                #[trigger] move_credit(l,r,lt,rt,s,v,i,j,u,a,limit,next,edges)))
    }
}
pub open spec fn allowed_game<P,U,A>(g:Game<P,U,A>,allow:spec_fn(U,A)->bool)->bool {
    forall|h:j::History<P>| (#[trigger] (g.env)(h)).is_some() ==> {
        let cmd=(g.env)(h).unwrap();allow(cmd.0,(g.host)(j::host_history(h),cmd.1))
    }
}
proof fn sum_contains(n:nat,f:spec_fn(nat)->real,k:nat)
    requires k<n,forall|z:nat| z<n ==> 0real<=#[trigger] f(z),
    ensures f(k)<=sum(n,f), decreases n,
{
    let last=(n-1) as nat;
    if k<last {sum_contains(last,f,k);} else {nonnegative_terms(last,f);}
}
proof fn atom_in_projection(m:nat,w:spec_fn(nat)->real,bin:spec_fn(nat)->nat,k:nat)
    requires k<m,forall|z:nat| z<m ==> 0real<=#[trigger] w(z),
    ensures w(k)<=projected_mass(m,w,bin,bin(k)),
{
    let pick=|z:nat|bin(z)==bin(k);let f=|z:nat|if pick(z) {w(z)} else {0real};
    sum_contains(m,f,k);
    assert(sum(m,f)==event_mass(m,w,pick));
}
proof fn avg_on_support(n:nat,w:spec_fn(nat)->real,f:spec_fn(nat)->real,g:spec_fn(nat)->real)
    requires forall|k:nat| k<n && #[trigger] w(k)!=0real ==> f(k)==g(k),
    ensures avg(n,w,f)==avg(n,w,g),
{
    assert forall|k:nat| k<n implies #[trigger] w(k)*f(k)==w(k)*g(k) by {
        if w(k)==0real {assert(w(k)*f(k)==w(k)*g(k)) by(nonlinear_arith) requires w(k)==0real;}
    }
    finite_terms(n,|k:nat|w(k)*f(k),|k:nat|w(k)*g(k));
}
#[verifier::auto_ext_equal(assert, ensures)]
pub proof fn all_strategy_bound<S,R,C,D,P,U,A>(l:j::World<S,C,P,U,A>,r:j::World<R,D,P,U,A>,
    lt:Tree<C>,rt:Tree<D>,s:S,v:R,i:Node,j:Node,h:j::History<P>,allow:spec_fn(U,A)->bool,
    d:nat,limit:real,g:Game<P,U,A>)
    requires reached_law(l,g,lt,s,h,i,d),reached_law(r,g,rt,v,h,j,d),strategy_certificate(l,r,lt,rt,allow,d)(s,v,i,j,limit),allowed_game(g,allow),
    ensures -limit<=rate(l,g,lt,s,h,i,d)-rate(r,g,rt,v,h,j,d)<=limit,
    decreases d,
{
    reveal_with_fuel(strategy_certificate,2);
    reveal_with_fuel(rates,2);
    if limit>=1real {
        reached_unit(l,g,lt,s,h,i,d);reached_unit(r,g,rt,v,h,j,d);
    } else if d>0 && (g.env)(h).is_some() && (lt.arity)(i)>0 {
        let prev=(d-1) as nat;
        let next=strategy_certificate(l,r,lt,rt,allow,prev);
        let cmd=(g.env)(h).unwrap();let a=(g.host)(j::host_history(h),cmd.1);
        assert(allow(cmd.0,a));
        let edges=choose|es:Seq<MatchEdge>|move_credit(l,r,lt,rt,s,v,i,j,cmd.0,a,limit,next,es);
        let m=edges.len();let w=|k:nat|edges[k as int].mass;
        let li=|k:nat|edges[k as int].left;let ri=|k:nat|edges[k as int].right;
        let err=|k:nat|edges[k as int].next;
        let x=children(l,g,lt,rates(l,g,lt,prev),s,h,i);let y=children(r,g,rt,rates(r,g,rt,prev),v,h,j);
        let p=|k:nat|(lt.mass)(i,k);let q=|k:nat|(rt.mass)(j,k);
        let xx=|k:nat|if p(k)>0real {x(k)} else {0real};
        let yy=|k:nat|if q(k)>0real {y(k)} else {0real};
        let ee=|k:nat|if w(k)>0real {err(k)} else {1real};
        assert forall|k:nat| k<(lt.arity)(i) implies 0real<=#[trigger] xx(k)<=1real by {
            if p(k)>0real {
                let out=j::advance(l,g.host,s,h,cmd,(lt.coin)(i,k));
                reached_unit(l,g,lt,out.0,h.push(out.1),i.push(k),prev);
            }
        }
        assert forall|k:nat| k<(rt.arity)(j) implies 0real<=#[trigger] yy(k)<=1real by {
            if q(k)>0real {
                let out=j::advance(r,g.host,v,h,cmd,(rt.coin)(j,k));
                reached_unit(r,g,rt,out.0,h.push(out.1),j.push(k),prev);
            }
        }
        assert forall|k:nat| k<m implies 0real<=#[trigger] w(k) && li(k)<(lt.arity)(i) && ri(k)<(rt.arity)(j) &&
            -ee(k)<=xx(li(k))-yy(ri(k))<=ee(k) by {
            let e=edges[k as int];
            if w(k)>0real {
                atom_in_projection(m,w,li,k);atom_in_projection(m,w,ri,k);
                assert(p(e.left)>0real && q(e.right)>0real);
                let left=j::advance(l,g.host,s,h,cmd,(lt.coin)(i,e.left));
                let right=j::advance(r,g.host,v,h,cmd,(rt.coin)(j,e.right));
                assert(left.1==right.1);
                all_strategy_bound(l,r,lt,rt,left.0,right.0,i.push(e.left),j.push(e.right),h.push(left.1),
                    allow,prev,e.next,g);
            }
        }
        transport_bound((lt.arity)(i),(rt.arity)(j),m,p,q,w,li,ri,xx,yy,ee);
        avg_on_support((lt.arity)(i),p,xx,x);
        avg_on_support((rt.arity)(j),q,yy,y);
        avg_on_support(m,w,|k:nat|1real-ee(k),|k:nat|1real-err(k));
        assert((|k:nat|1real-err(k)) =~= (|k:nat|1real-edges[k as int].next));
    }
}
}

verus! {
pub type MatchedStates<S,R> = spec_fn(S,R,Node,Node)->bool;
pub open spec fn preserves<S,R>(rel:MatchedStates<S,R>)->Continuations<S,R> {
    |s:S,v:R,i:Node,j:Node,e:real|e==0real && rel(s,v,i,j)
}
// One local invariant may be reused at every matched prefix.
pub open spec fn invariant_moves<S,R,C,D,P,U,A>(l:j::World<S,C,P,U,A>,r:j::World<R,D,P,U,A>,
    lt:Tree<C>,rt:Tree<D>,allow:spec_fn(U,A)->bool,rel:MatchedStates<S,R>,err:real)->bool {
    forall|s:S,v:R,i:Node,j:Node| #[trigger] rel(s,v,i,j) ==>
        (((lt.arity)(i)==0 && (rt.arity)(j)==0) ||
         ((lt.arity)(i)>0 && (rt.arity)(j)>0 && forall|u:U,a:A| #[trigger] allow(u,a) ==>
            exists|es:Seq<MatchEdge>| #[trigger] move_credit(l,r,lt,rt,s,v,i,j,u,a,err,preserves(rel),es)))
}
pub open spec fn survival(d:nat,err:real)->real decreases d {
    if d==0 {1real} else {(1real-err)*survival((d-1) as nat,err)}
}
proof fn survival_unit(d:nat,err:real)
    requires 0real<=err<=1real, ensures 0real<=survival(d,err)<=1real, decreases d,
{
    if d>0 {
        let prev=(d-1) as nat;survival_unit(prev,err);
        assert(0real<=(1real-err)*survival(prev,err)<=1real) by(nonlinear_arith)
            requires 0real<=err<=1real,0real<=survival(prev,err)<=1real;
    }
}
proof fn flat_credit(m:nat,w:spec_fn(nat)->real,f:spec_fn(nat)->real,c:real)
    requires forall|k:nat| k<m && w(k)!=0real ==> #[trigger] f(k)==c,
    ensures avg(m,w,f)==sum(m,w)*c, decreases m,
{
    if m>0 {
        let k=(m-1) as nat;flat_credit(k,w,f,c);
        assert((sum(k,w)+w(k))*c==sum(k,w)*c+w(k)*c) by(nonlinear_arith);
    }
}
#[verifier::auto_ext_equal(assert, ensures)]
proof fn same_projection(m:nat,w:spec_fn(nat)->real,mass:spec_fn(nat)->real,
    bin:spec_fn(nat)->nat,old:spec_fn(nat)->nat,k:nat)
    requires forall|z:nat| z<m ==> #[trigger] w(z)==mass(z),
        forall|z:nat| z<m ==> #[trigger] bin(z)==old(z),
    ensures projected_mass(m,w,bin,k)==projected_mass(m,mass,old,k), decreases m,
{
    if m>0 {
        let z=(m-1) as nat;
        same_projection(z,w,mass,bin,old,k);
        assert(w(z)==mass(z));assert(bin(z)==old(z));
        assert(projected_mass(m,w,bin,k)==projected_mass(z,w,bin,k)+(if bin(z)==k {w(z)} else {0real}));
        assert(projected_mass(m,mass,old,k)==projected_mass(z,mass,old,k)+(if old(z)==k {mass(z)} else {0real}));
    }
}
#[verifier::auto_ext_equal(assert, ensures)]
proof fn continuation_credit<S,R,C,D,P,U,A>(l:j::World<S,C,P,U,A>,r:j::World<R,D,P,U,A>,
    lt:Tree<C>,rt:Tree<D>,s:S,v:R,i:Node,j:Node,u:U,a:A,err:real,keep:real,limit:real,
    rel:MatchedStates<S,R>,next:Continuations<S,R>,old:Seq<MatchEdge>)
    requires move_credit(l,r,lt,rt,s,v,i,j,u,a,err,preserves(rel),old),
        keep>=0real,1real-(1real-err)*keep<=limit,
        forall|k:nat| k<old.len() ==> {
            let e=#[trigger] old[k as int];
            let x=l(s,u,a,(lt.coin)(i,e.left));let y=r(v,u,a,(rt.coin)(j,e.right));
            e.mass>0real ==> next(x.0,y.0,i.push(e.left),j.push(e.right),1real-keep)
        },
    ensures exists|es:Seq<MatchEdge>| #[trigger] move_credit(l,r,lt,rt,s,v,i,j,u,a,limit,next,es),
{
    let m=old.len();let mass=|k:nat|old[k as int].mass;
    let es=Seq::new(m,|k:int| MatchEdge{left:old[k].left,right:old[k].right,mass:old[k].mass,next:1real-keep});
    // The sequences agree only inside their bounds. Project budgets
    // there without making any assertion about out-of-range indexing.
    flat_credit(m,mass,|k:nat|1real-old[k as int].next,1real);
    let w=|k:nat|es[k as int].mass;
    finite_terms(m,w,mass);
    flat_credit(m,w,|k:nat|1real-es[k as int].next,keep);
    assert(sum(m,w)*keep>=(1real-err)*keep) by(nonlinear_arith)
        requires sum(m,w)>=1real-err,keep>=0real;
    assert forall|k:nat| k<(lt.arity)(i) implies
        projected_mass(m,w,|z:nat|es[z as int].left,k)<=#[trigger] (lt.mass)(i,k) by {
        same_projection(m,w,mass,|z:nat|es[z as int].left,|z:nat|old[z as int].left,k);
    }
    assert forall|k:nat| k<(rt.arity)(j) implies
        projected_mass(m,w,|z:nat|es[z as int].right,k)<=#[trigger] (rt.mass)(j,k) by {
        same_projection(m,w,mass,|z:nat|es[z as int].right,|z:nat|old[z as int].right,k);
    }
    assert(move_credit(l,r,lt,rt,s,v,i,j,u,a,limit,next,es));
}
#[verifier::auto_ext_equal(assert, ensures)]
pub proof fn invariant_certificate<S,R,C,D,P,U,A>(l:j::World<S,C,P,U,A>,r:j::World<R,D,P,U,A>,
    lt:Tree<C>,rt:Tree<D>,allow:spec_fn(U,A)->bool,rel:MatchedStates<S,R>,err:real,s:S,v:R,i:Node,j:Node,d:nat)
    requires 0real<=err<=1real,invariant_moves(l,r,lt,rt,allow,rel,err),rel(s,v,i,j),
    ensures strategy_certificate(l,r,lt,rt,allow,d)(s,v,i,j,1real-survival(d,err)), decreases d,
{
    reveal_with_fuel(strategy_certificate,2);
    survival_unit(d,err);
    if d>0 && (lt.arity)(i)>0 {
        let prev=(d-1) as nat;survival_unit(prev,err);
        let keep=survival(prev,err);let limit=1real-survival(d,err);
        let next=strategy_certificate(l,r,lt,rt,allow,prev);
        assert forall|u:U,a:A| #[trigger] allow(u,a) implies exists|es:Seq<MatchEdge>|
            #[trigger] move_credit(l,r,lt,rt,s,v,i,j,u,a,limit,next,es) by {
            let old=choose|es:Seq<MatchEdge>|move_credit(l,r,lt,rt,s,v,i,j,u,a,err,preserves(rel),es);
            assert forall|k:nat| k<old.len() implies {
                let e=#[trigger] old[k as int];
                let x=l(s,u,a,(lt.coin)(i,e.left));let y=r(v,u,a,(rt.coin)(j,e.right));
                e.mass>0real ==> next(x.0,y.0,i.push(e.left),j.push(e.right),1real-keep)
            } by {
                let e=old[k as int];
                let x=l(s,u,a,(lt.coin)(i,e.left));let y=r(v,u,a,(rt.coin)(j,e.right));
                if e.mass>0real {invariant_certificate(l,r,lt,rt,allow,rel,err,x.0,y.0,i.push(e.left),j.push(e.right),prev);}
            }
            continuation_credit(l,r,lt,rt,s,v,i,j,u,a,err,keep,limit,rel,next,old);
        }
    }
}
}

verus! {
// At action false the witness pairs equal coin indices. At action true
// the right world flips its coin and the witness swaps the two indices.
pub open spec fn switch_fixture()->(j::World<(),bool,bool,(),bool>,j::World<(),bool,bool,(),bool>,Tree<bool>) {
    (|_:(),_:(),_a:bool,c:bool|((),c,seq![]),
     |_:(),_:(),a:bool,c:bool|((),a!=c,seq![]),
     Tree{arity:|_:Node|2nat,mass:|_:Node,_:nat|1real/2real,coin:|_:Node,k:nat|k==1})
}
proof fn switch_move(i:Node,j:Node,a:bool)
    ensures ({
        let (l,r,t)=switch_fixture();let rel=|_:(),_:(),_:Node,_:Node|true;
        exists|es:Seq<MatchEdge>| #[trigger] move_credit(l,r,t,t,(),(),i,j,(),a,0real,preserves(rel),es)
    }),
{
    let (l,r,t)=switch_fixture();let rel=|_:(),_:(),_:Node,_:Node|true;
    let es=seq![MatchEdge{left:0,right:if a {1} else {0},mass:1real/2real,next:0real},
                MatchEdge{left:1,right:if a {0} else {1},mass:1real/2real,next:0real}];
    reveal_with_fuel(sum,3);
    assert forall|k:nat| k<2 implies {
        let e=#[trigger] es[k as int];
        &&& e.mass==1real/2real && e.left<2 && e.right<2 && e.next==0real
        &&& (e.left==1)==(a!=(e.right==1))
    } by {if k!=0 {assert(k==1);} }
    assert(move_credit(l,r,t,t,(),(),i,j,(),a,0real,preserves(rel),es));
}
proof fn perfect_survival(d:nat)
    ensures survival(d,0real)==1real, decreases d,
{if d>0 {perfect_survival((d-1) as nat);}}

pub proof fn switch_all_games(g:Game<bool,(),bool>,d:nat)
    ensures ({
        let (l,r,t)=switch_fixture();
        rate(l,g,t,(),seq![],seq![],d)==rate(r,g,t,(),seq![],seq![],d)
    }),
{
    let (l,r,t)=switch_fixture();let rel=|_:(),_:(),_:Node,_:Node|true;let allow=|_:(),_:bool|true;
    assert forall|s:(),v:(),i:Node,j:Node| #[trigger] rel(s,v,i,j) implies
        forall|u:(),a:bool| #[trigger] allow(u,a) ==> exists|es:Seq<MatchEdge>|
            #[trigger] move_credit(l,r,t,t,s,v,i,j,u,a,0real,preserves(rel),es) by {
        assert forall|u:(),a:bool| #[trigger] allow(u,a) implies exists|es:Seq<MatchEdge>|
            #[trigger] move_credit(l,r,t,t,s,v,i,j,u,a,0real,preserves(rel),es) by {switch_move(i,j,a);}
    }
    reveal_with_fuel(sum,3);
    invariant_certificate(l,r,t,t,allow,rel,0real,(),(),seq![],seq![],d);
    perfect_survival(d);
    valid_reached(l,g,t,(),seq![],seq![],d);valid_reached(r,g,t,(),seq![],seq![],d);
    all_strategy_bound(l,r,t,t,(),(),seq![],seq![],seq![],allow,d,0real,g);
}
}

verus! {
// A single strategy-independent law premise suffices down to the horizon.
pub open spec fn bounded_kernel<C>(t:Tree<C>,node:Node,d:nat)->bool decreases d {
    let n=(t.arity)(node);
    d>0 && n>0 ==> {
        &&& sum(n,|k:nat|(t.mass)(node,k))==1real
        &&& forall|k:nat| k<n ==> 0real<=#[trigger] (t.mass)(node,k)
        &&& forall|k:nat| k<n && #[trigger] (t.mass)(node,k)>0real ==>
            bounded_kernel(t,node.push(k),(d-1) as nat)
    }
}
pub proof fn bounded_reached<S,C,P,U,A>(world:j::World<S,C,P,U,A>,g:Game<P,U,A>,t:Tree<C>,s:S,
    h:j::History<P>,node:Node,d:nat)
    requires bounded_kernel(t,node,d),
    ensures reached_law(world,g,t,s,h,node,d), decreases d,
{
    if d>0 && (t.arity)(node)>0 && (g.env)(h).is_some() {
        assert forall|k:nat| k<(t.arity)(node) && (t.mass)(node,k)>0real implies {
            let out=j::advance(world,g.host,s,h,(g.env)(h).unwrap(),#[trigger] (t.coin)(node,k));
            reached_law(world,g,t,out.0,h.push(out.1),node.push(k),(d-1) as nat)
        } by {
            let out=j::advance(world,g.host,s,h,(g.env)(h).unwrap(),(t.coin)(node,k));
            bounded_reached(world,g,t,out.0,h.push(out.1),node.push(k),(d-1) as nat);
        }
    }
}
pub proof fn valid_bounded<C>(t:Tree<C>,node:Node,d:nat)
    requires valid(t),ensures bounded_kernel(t,node,d),decreases d,
{
    if d>0 && (t.arity)(node)>0 {
        assert forall|k:nat| k<(t.arity)(node) && #[trigger] (t.mass)(node,k)>0real implies
            bounded_kernel(t,node.push(k),(d-1) as nat) by {valid_bounded(t,node.push(k),(d-1) as nat);}
    }
}
}

verus! {
pub proof fn unused_uniform_example(g:Game<bool,(),bool>,d:nat)
    ensures ({
        let (l,_,_)=switch_fixture();
        let r:j::World<(),bool,bool,(),bool>=|_:(),_:(),_:bool,_:bool|((),false,seq![]);
        let t=unused_kernel();
        &&& !valid(t) && bounded_kernel(t,seq![],d)
        &&& rate(l,g,t,(),seq![],seq![],d)==rate(r,g,t,(),seq![],seq![],d)
    }),
{
    let (l,_,_)=switch_fixture();
    let r:j::World<(),bool,bool,(),bool>=|_:(),_:(),_:bool,_:bool|((),false,seq![]);
    let t=unused_kernel();let root=Seq::<nat>::empty();let allow=|_:(),_:bool|true;
    zero_branch_example(l,g,(),seq![]);
    reveal_with_fuel(bounded_kernel,2);reveal_with_fuel(strategy_certificate,3);reveal_with_fuel(sum,3);
    assert(root.push(0nat)!=seq![1nat]) by {assert(root.push(0nat)[0]==0nat);}
    assert((t.arity)(root.push(0nat))==0);
    assert(bounded_kernel(t,root,d));
    if d>0 {
        let next=strategy_certificate(l,r,t,t,allow,(d-1) as nat);
        assert forall|u:(),a:bool| #[trigger] allow(u,a) implies exists|es:Seq<MatchEdge>|
            #[trigger] move_credit(l,r,t,t,(),(),root,root,u,a,0real,next,es) by {
            let es=seq![MatchEdge{left:0,right:0,mass:1real,next:0real},
                        MatchEdge{left:1,right:1,mass:0real,next:-1real}];
            assert(move_credit(l,r,t,t,(),(),root,root,u,a,0real,next,es));
        }
    }
    bounded_reached(l,g,t,(),seq![],root,d);bounded_reached(r,g,t,(),seq![],root,d);
    all_strategy_bound(l,r,t,t,(),(),root,root,seq![],allow,d,0real,g);
}
}

verus! {
// The remaining count is proof state. It need not be observable, and the
// choice of whether to spend one opportunity may depend on the current move.
pub type OpportunityRelation<S,R> = spec_fn(S,R,Node,Node,nat)->bool;
pub open spec fn counted_move<S,R,C,D,P,U,A>(l:j::World<S,C,P,U,A>,r:j::World<R,D,P,U,A>,
    lt:Tree<C>,rt:Tree<D>,s:S,v:R,i:Node,j:Node,u:U,a:A,err:real,rel:OpportunityRelation<S,R>,
    remaining:nat,spend:bool,es:Seq<MatchEdge>)->bool {
    let after=if spend {(remaining-1) as nat} else {remaining};
    &&& spend ==> remaining>0
    &&& move_credit(l,r,lt,rt,s,v,i,j,u,a,if spend {err} else {0real},
        preserves(|s:S,v:R,i:Node,j:Node|rel(s,v,i,j,after)),es)
}
pub open spec fn counted_moves<S,R,C,D,P,U,A>(l:j::World<S,C,P,U,A>,r:j::World<R,D,P,U,A>,
    lt:Tree<C>,rt:Tree<D>,allow:spec_fn(U,A)->bool,rel:OpportunityRelation<S,R>,err:real)->bool {
    forall|s:S,v:R,i:Node,j:Node,b:nat| #[trigger] rel(s,v,i,j,b) ==>
        (((lt.arity)(i)==0 && (rt.arity)(j)==0) ||
         ((lt.arity)(i)>0 && (rt.arity)(j)>0 && forall|u:U,a:A| #[trigger] allow(u,a) ==>
            exists|spend:bool,es:Seq<MatchEdge>| #[trigger] counted_move(l,r,lt,rt,s,v,i,j,u,a,err,rel,b,spend,es)))
}
#[verifier::auto_ext_equal(assert, ensures)]
pub proof fn counted_certificate<S,R,C,D,P,U,A>(l:j::World<S,C,P,U,A>,r:j::World<R,D,P,U,A>,
    lt:Tree<C>,rt:Tree<D>,allow:spec_fn(U,A)->bool,rel:OpportunityRelation<S,R>,err:real,
    s:S,v:R,i:Node,j:Node,remaining:nat,d:nat)
    requires 0real<=err<=1real,counted_moves(l,r,lt,rt,allow,rel,err),rel(s,v,i,j,remaining),
    ensures strategy_certificate(l,r,lt,rt,allow,d)(s,v,i,j,1real-survival(remaining,err)), decreases d,
{
    reveal_with_fuel(strategy_certificate,2);
    survival_unit(remaining,err);
    if d>0 && (lt.arity)(i)>0 {
        let prev=(d-1) as nat;let next=strategy_certificate(l,r,lt,rt,allow,prev);
        let limit=1real-survival(remaining,err);
        assert forall|u:U,a:A| #[trigger] allow(u,a) implies exists|es:Seq<MatchEdge>|
            #[trigger] move_credit(l,r,lt,rt,s,v,i,j,u,a,limit,next,es) by {
            let (spend,old)=choose|spend:bool,es:Seq<MatchEdge>|
                #[trigger] counted_move(l,r,lt,rt,s,v,i,j,u,a,err,rel,remaining,spend,es);
            let after=if spend {(remaining-1) as nat} else {remaining};
            let step=if spend {err} else {0real};let keep=survival(after,err);
            survival_unit(after,err);
            let related=|s:S,v:R,i:Node,j:Node|rel(s,v,i,j,after);
            assert forall|k:nat| k<old.len() implies {
                let e=#[trigger] old[k as int];
                let x=l(s,u,a,(lt.coin)(i,e.left));let y=r(v,u,a,(rt.coin)(j,e.right));
                e.mass>0real ==> next(x.0,y.0,i.push(e.left),j.push(e.right),1real-keep)
            } by {
                let e=old[k as int];
                let x=l(s,u,a,(lt.coin)(i,e.left));let y=r(v,u,a,(rt.coin)(j,e.right));
                if e.mass>0real {counted_certificate(l,r,lt,rt,allow,rel,err,x.0,y.0,i.push(e.left),j.push(e.right),after,prev);}
            }
            continuation_credit(l,r,lt,rt,s,v,i,j,u,a,step,keep,limit,related,next,old);
        }
    }
}
}

verus! {
use crate::atomic_publication as slot;
// Compare the single-slot instruction results with a channel that can
// erase the first returned sample. Both worlds execute the actual transition.
pub open spec fn slot_channel(erase:bool)->j::World<u8,bool,slot::Result,(),slot::Event> {
    |s:u8,_u:(),a:slot::Event,miss:bool| {
        let (next,result)=slot::instruction(s,a);
        (next,if erase && miss && a is Probe {slot::Result::Sample(None)} else {result},seq![])
    }
}
pub open spec fn slot_remaining()->OpportunityRelation<u8,u8> {
    |s:u8,v:u8,_i:Node,_j:Node,b:nat|s==v && b==(if s==3 {0nat} else {1nat})
}
pub open spec fn miss_tree(err:real)->Tree<bool> {
    Tree{arity:|_:Node|2nat,mass:|_:Node,k:nat|if k==0 {1real-err} else {err},coin:|_:Node,k:nat|k==1}
}
#[verifier::auto_ext_equal(assert, ensures)]
proof fn slot_move(s:u8,i:Node,j:Node,a:slot::Event,err:real,b:nat)
    requires 0real<=err<=1real,slot_remaining()(s,s,i,j,b),
    ensures ({
        let t=miss_tree(err);
        exists|spend:bool,es:Seq<MatchEdge>| #[trigger] counted_move(slot_channel(false),slot_channel(true),
            t,t,s,s,i,j,(),a,err,slot_remaining(),b,spend,es)
    }),
{
    let t=miss_tree(err);let spend=s!=3 && a is Probe;
    let es=seq![MatchEdge{left:0,right:0,mass:1real-err,next:0real},
                MatchEdge{left:1,right:1,mass:if spend {0real} else {err},next:0real}];
    let after=if spend {(b-1) as nat} else {b};
    let post=|x:u8,y:u8,ni:Node,nj:Node|slot_remaining()(x,y,ni,nj,after);
    reveal_with_fuel(sum,3);
    assert forall|k:nat| k<2 implies {
        let e=#[trigger] es[k as int];
        let x=slot_channel(false)(s,(),a,(t.coin)(i,e.left));
        let y=slot_channel(true)(s,(),a,(t.coin)(j,e.right));
        &&& e.left<2 && e.right<2 && e.mass>=0real
        &&& e.mass>0real ==> (x.1==y.1 && x.2==y.2 && preserves(post)(x.0,y.0,i.push(e.left),j.push(e.right),e.next))
    } by {if k!=0 {assert(k==1);} match a {slot::Event::Probe=>{},slot::Event::Publish(_)=>{},slot::Event::Other=>{}}}
    let w=|k:nat|es[k as int].mass;
    assert forall|k:nat| k<2 implies projected_mass(2,w,|z:nat|es[z as int].left,k)<=#[trigger] (t.mass)(i,k) by {
        if k!=0 {assert(k==1);}
    }
    assert forall|k:nat| k<2 implies projected_mass(2,w,|z:nat|es[z as int].right,k)<=#[trigger] (t.mass)(j,k) by {
        if k!=0 {assert(k==1);}
    }
    let step=if spend {err} else {0real};
    flat_credit(2,w,|k:nat|1real-es[k as int].next,1real);
    assert(sum(2,w)==1real-step);
    assert(es.len()==2 && (t.arity)(i)==2 && (t.arity)(j)==2);
    assert(1real-avg(es.len(),w,|k:nat|1real-es[k as int].next)<=step);
    assert(move_credit(slot_channel(false),slot_channel(true),t,t,s,s,i,j,(),a,step,preserves(post),es));
    assert(counted_move(slot_channel(false),slot_channel(true),t,t,s,s,i,j,(),a,err,slot_remaining(),b,spend,es));
}
pub proof fn single_probe_bound(err:real,g:Game<slot::Result,(),slot::Event>,d:nat)
    requires 0real<=err<=1real,
    ensures ({
        let t=miss_tree(err);let root=Seq::<nat>::empty();
        -err<=rate(slot_channel(false),g,t,2,seq![],root,d)-rate(slot_channel(true),g,t,2,seq![],root,d)<=err
    }),
{
    let t=miss_tree(err);let root=Seq::<nat>::empty();let l=slot_channel(false);let r=slot_channel(true);
    let allow=|_:(),_:slot::Event|true;let rel=slot_remaining();
    assert forall|s:u8,v:u8,i:Node,j:Node,b:nat| #[trigger] rel(s,v,i,j,b) implies
        forall|u:(),a:slot::Event| #[trigger] allow(u,a) ==> exists|spend:bool,es:Seq<MatchEdge>|
            #[trigger] counted_move(l,r,t,t,s,v,i,j,u,a,err,rel,b,spend,es) by {
        assert forall|u:(),a:slot::Event| #[trigger] allow(u,a) implies exists|spend:bool,es:Seq<MatchEdge>|
            #[trigger] counted_move(l,r,t,t,s,v,i,j,u,a,err,rel,b,spend,es) by {slot_move(s,i,j,a,err,b);}
    }
    reveal_with_fuel(sum,3);reveal_with_fuel(survival,2);
    counted_certificate(l,r,t,t,allow,rel,err,2,2,root,root,1,d);
    valid_reached(l,g,t,2,seq![],root,d);valid_reached(r,g,t,2,seq![],root,d);
    all_strategy_bound(l,r,t,t,2,2,root,root,seq![],allow,d,err,g);
}
}

verus! {
pub proof fn attained_probe_error(err:real)
    requires 0real<=err<=1real,
    ensures ({
        let t=miss_tree(err);let root=Seq::<nat>::empty();
        let g=Game{env:|_:j::History<slot::Result>|Some(((),seq![])),
            host:|h:j::HostHistory<slot::Result>,_|if h.len()==0 {slot::Event::Publish(0)} else {slot::Event::Probe},
            test:|h:j::History<slot::Result>|h.len()==2 && h[1].public==slot::Result::Sample(Some(0))};
        rate(slot_channel(false),g,t,2,seq![],root,2)-rate(slot_channel(true),g,t,2,seq![],root,2)==err
    }),
{
    let t=miss_tree(err);let root=Seq::<nat>::empty();
    let g=Game{env:|_:j::History<slot::Result>|Some(((),seq![])),
        host:|h:j::HostHistory<slot::Result>,_|if h.len()==0 {slot::Event::Publish(0)} else {slot::Event::Probe},
        test:|h:j::History<slot::Result>|h.len()==2 && h[1].public==slot::Result::Sample(Some(0))};
    let h=seq![j::Round{signal:seq![],public:slot::Result::Published(true),private:seq![]}];
    reveal_with_fuel(sum,3);reveal_with_fuel(rates,3);
    assert(j::host_history(h).len()==1);
    assert forall|k:nat| k<2 implies
        rate(slot_channel(false),g,t,0,h,#[trigger] root.push(k),1)==1real &&
        rate(slot_channel(true),g,t,0,h,root.push(k),1)==1real-err by {
        let yes=j::advance(slot_channel(false),g.host,0,h,((),seq![]),true);
        let no=j::advance(slot_channel(true),g.host,0,h,((),seq![]),true);
        assert((g.test)(h.push(yes.1)) && !(g.test)(h.push(no.1)));
    }
    assert((1real-err)*(1real-err)+err*(1real-err)==1real-err) by(nonlinear_arith);
}
}

verus! {
// An index is a hidden session parameter. Each arm uses its own original
// conditional tree, state, and complete observed startup history at that index.
pub struct Session<S,C,P> {
    pub mass:spec_fn(nat)->real,
    pub state:spec_fn(nat)->Option<S>,
    pub history:spec_fn(nat)->j::History<P>,
    pub tree:spec_fn(nat)->Tree<C>,
}
pub open spec fn session_rate<S,C,P,U,A>(world:j::World<S,C,P,U,A>,g:Game<P,U,A>,
    session:Session<S,C,P>,n:nat,d:nat)->real {
    avg(n,session.mass,|i:nat|launch_rate(world,(session.state)(i),g,(session.tree)(i),(session.history)(i),d))
}
pub open spec fn session_law<S,C,P>(session:Session<S,C,P>,n:nat,d:nat)->bool {
    &&& sum(n,session.mass)==1real
    &&& forall|i:nat| i<n ==> 0real<=#[trigger] (session.mass)(i) &&
        ((session.mass)(i)>0real && (session.state)(i).is_some() ==> bounded_kernel((session.tree)(i),seq![],d))
}
pub open spec fn session_certificate<S,R,C,D,P,U,A>(l:j::World<S,C,P,U,A>,r:j::World<R,D,P,U,A>,
    left:Session<S,C,P>,right:Session<R,D,P>,allow:spec_fn(U,A)->bool,n:nat,d:nat,e:spec_fn(nat)->real)->bool {
    &&& session_law(left,n,d) && session_law(right,n,d)
    &&& forall|i:nat| i<n ==> {
        &&& 0real<=#[trigger] e(i)<=1real
        &&& (left.mass)(i)>0real && (right.mass)(i)>0real && e(i)<1real ==> {
            &&& (left.history)(i)==(right.history)(i)
            &&& match ((left.state)(i),(right.state)(i)) {
                (Some(s),Some(v))=>strategy_certificate(l,r,(left.tree)(i),(right.tree)(i),allow,d)(s,v,seq![],seq![],e(i)),
                (None,None)=>true,
                _=>false,
            }
        }
    }
}
proof fn session_unit<S,C,P,U,A>(world:j::World<S,C,P,U,A>,g:Game<P,U,A>,s:Session<S,C,P>,n:nat,d:nat,i:nat)
    requires session_law(s,n,d),i<n,(s.mass)(i)>0real,
    ensures 0real<=launch_rate(world,(s.state)(i),g,(s.tree)(i),(s.history)(i),d)<=1real,
{
    if let Some(v)=(s.state)(i) {
        bounded_reached(world,g,(s.tree)(i),v,(s.history)(i),seq![],d);
        reached_unit(world,g,(s.tree)(i),v,(s.history)(i),seq![],d);
    }
}
pub proof fn session_bound<S,R,C,D,P,U,A>(l:j::World<S,C,P,U,A>,r:j::World<R,D,P,U,A>,
    left:Session<S,C,P>,right:Session<R,D,P>,allow:spec_fn(U,A)->bool,n:nat,d:nat,e:spec_fn(nat)->real,g:Game<P,U,A>)
    requires session_certificate(l,r,left,right,allow,n,d,e),allowed_game(g,allow),
    ensures ({
        let bound=1real-retained(n,left.mass,right.mass,e);
        -bound<=session_rate(l,g,left,n,d)-session_rate(r,g,right,n,d)<=bound
    }),
{
    let p=left.mass;let q=right.mass;
    let x=|i:nat|launch_rate(l,(left.state)(i),g,(left.tree)(i),(left.history)(i),d);
    let y=|i:nat|launch_rate(r,(right.state)(i),g,(right.tree)(i),(right.history)(i),d);
    let xx=|i:nat|if p(i)>0real {x(i)} else {0real};
    let yy=|i:nat|if q(i)>0real {y(i)} else {0real};
    assert forall|i:nat| i<n implies 0real<=#[trigger] p(i) && 0real<=q(i) &&
        0real<=xx(i)<=1real && 0real<=yy(i)<=1real && 0real<=e(i)<=1real &&
        (p(i)>0real && q(i)>0real ==> -e(i)<=xx(i)-yy(i)<=e(i)) by {
        if p(i)>0real {session_unit(l,g,left,n,d,i);}
        if q(i)>0real {session_unit(r,g,right,n,d,i);}
        if p(i)>0real && q(i)>0real && e(i)<1real && (left.state)(i).is_some() {
            assert((left.history)(i)==(right.history)(i));
            let s=(left.state)(i).unwrap();let v=(right.state)(i).unwrap();let h=(left.history)(i);
            bounded_reached(l,g,(left.tree)(i),s,h,seq![],d);bounded_reached(r,g,(right.tree)(i),v,h,seq![],d);
            all_strategy_bound(l,r,(left.tree)(i),(right.tree)(i),s,v,seq![],seq![],h,allow,d,e(i),g);
        }
    }
    startup_overlap(n,p,q,xx,yy,e);
    avg_on_support(n,p,xx,x);avg_on_support(n,q,yy,y);
}
}

verus! {
pub open spec fn phase_band(start:nat,width:nat,c:real)->spec_fn(nat)->real {
    |i:nat|if start<=i<start+width {c} else {0real}
}
pub open spec fn phase_mass(start:nat,width:nat)->spec_fn(nat)->real {
    phase_band(start,width,1real/(width as real))
}
pub open spec fn phase_overlap(width:nat,shift:nat)->nat {
    if shift<width {(width-shift) as nat} else {0}
}
spec fn band_count(n:nat,start:nat,width:nat)->nat {
    if n<=start {0nat} else if n<start+width {(n-start) as nat} else {width}
}
proof fn band_weight(n:nat,start:nat,width:nat,c:real)
    ensures sum(n,phase_band(start,width,c))==(band_count(n,start,width) as real)*c,
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;band_weight(k,start,width,c);
        let x=band_count(k,start,width);let y=band_count(n,start,width);
        if start<=k<start+width {
            assert(y==x+1);
            assert((y as real)*c==(x as real)*c+c) by(nonlinear_arith) requires y==x+1;
        } else {assert(x==y);}
    } else {assert(0real*c==0real) by(nonlinear_arith);}
}
pub proof fn phase_session_cost(width:nat,shift:nat,err:real)
    requires width>0,0real<=err<=1real,
    ensures ({
        let p=phase_mass(0,width);let q=phase_mass(shift,width);let n=width+shift;
        &&& sum(n,p)==1real && sum(n,q)==1real
        &&& retained(n,p,q,|_:nat|err)==(phase_overlap(width,shift) as real/(width as real))*(1real-err)
    }),
{
    let p=phase_mass(0,width);let q=phase_mass(shift,width);let n=width+shift;
    let common=phase_overlap(width,shift);let one=1real/(width as real);let c=one*(1real-err);
    assert(one>0real && (width as real)*one==1real) by(nonlinear_arith) requires width>0,one==1real/(width as real);
    band_weight(n,0,width,one);band_weight(n,shift,width,one);band_weight(n,shift,common,c);
    assert(0real*(1real-err)==0real) by(nonlinear_arith);
    let reward=|i:nat|shared_mass(p(i),q(i))*(1real-(|_:nat|err)(i));
    assert forall|i:nat| #[trigger] reward(i)==phase_band(shift,common,c)(i) by {
        if shift<=i && i<width {assert(phase_band(shift,common,c)(i)==c);}
        else {assert(shared_mass(p(i),q(i))==0real);}
    }
    finite_terms(n,reward,phase_band(shift,common,c));
    assert(sum(n,reward)==retained(n,p,q,|_:nat|err));
    assert((common as real)*c==(common as real/(width as real))*(1real-err)) by(nonlinear_arith)
        requires width>0,one==1real/(width as real),c==one*(1real-err);
}
// One exact read accepts phases in the real-only part of the window.
#[verifier::auto_ext_equal(assert, ensures)]
pub proof fn phase_test_attains(width:nat,shift:nat)
    requires width>0,
    ensures ({
        let p=phase_mass(0,width);let q=phase_mass(shift,width);let n=width+shift;
        event_mass(n,p,|i:nat|i<shift)-event_mass(n,q,|i:nat|i<shift)==
            1real-phase_overlap(width,shift) as real/(width as real)
    }),
{
    let p=phase_mass(0,width);let q=phase_mass(shift,width);let n=width+shift;
    let k=if shift<width {shift} else {width};let one=1real/(width as real);
    band_weight(n,0,k,one);band_weight(n,0,0,one);
    let pick=|i:nat|i<shift;
    finite_terms(n,|i:nat|if pick(i) {p(i)} else {0real},phase_band(0,k,one));
    finite_terms(n,|i:nat|if pick(i) {q(i)} else {0real},phase_band(0,0,one));
    assert(0real*one==0real) by(nonlinear_arith);
    assert((k as real)*one==1real-phase_overlap(width,shift) as real/(width as real)) by(nonlinear_arith)
        requires width>0,k+phase_overlap(width,shift)==width,one==1real/(width as real);
}
}

verus! {
// Two exact readings cancel any persistent offset. If the spacing differs
// deterministically, the session phase distribution cannot mask that fact.
pub open spec fn clock_step(spacing:nat)->j::World<nat,(),nat,(),()> {
    |tick:nat,_u:(),_a:(),_:()|(tick+spacing,tick,seq![])
}
pub open spec fn elapsed_game(spacing:nat)->Game<nat,(),()> {
    Game{env:|_:j::History<nat>|Some(((),seq![])),host:|_,_|(),
        test:|h:j::History<nat>|h.len()==2 && h[1].public==h[0].public+spacing}
}
pub open spec fn phase_clock(mass:spec_fn(nat)->real)->Session<nat,(),nat> {
    Session{mass,state:|i:nat|Some(i),history:|_|seq![],
        tree:|_|Tree{arity:|_|1nat,mass:|_,_|1real,coin:|_,_|()}}
}
proof fn elapsed_rate(spacing:nat,test:nat,n:nat,p:spec_fn(nat)->real)
    ensures session_rate(clock_step(spacing),elapsed_game(test),phase_clock(p),n,2)==
        if spacing==test {sum(n,p)} else {0real},
{
    let s=phase_clock(p);let world=clock_step(spacing);let g=elapsed_game(test);
    let f=|i:nat|launch_rate(world,(s.state)(i),g,(s.tree)(i),(s.history)(i),2);
    let answer=if spacing==test {1real} else {0real};
    assert forall|i:nat| i<n implies #[trigger] f(i)==answer by {
        reveal_with_fuel(rates,3);reveal_with_fuel(sum,2);
        let h=seq![j::Round{signal:seq![],public:i,private:seq![]},
                   j::Round{signal:seq![],public:i+spacing,private:seq![]}];
        assert((g.test)(h)==(spacing==test));
    }
    flat_credit(n,p,f,answer);
}
pub proof fn elapsed_distinguishes(a:nat,b:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,n:nat)
    requires a!=b,sum(n,p)==1real,sum(n,q)==1real,forall|i:nat| i<n ==> 0real<=#[trigger] p(i) && 0real<=q(i),
    ensures session_rate(clock_step(a),elapsed_game(a),phase_clock(p),n,2)-
        session_rate(clock_step(b),elapsed_game(a),phase_clock(q),n,2)==1real,
{elapsed_rate(a,a,n,p);elapsed_rate(b,a,n,q);}
}

verus! {
// Each row represents distinct complete histories with constant certified
// mass per history. Their labels can be numbered consecutively in any order.
pub struct HistoryBand {pub count:nat,pub left:real,pub right:real}
pub open spec fn band_totals(bands:Seq<HistoryBand>)->(nat,real) decreases bands.len() {
    if bands.len()==0 {(0nat,0real)} else {
        let (n,c)=band_totals(bands.drop_last());let b=bands.last();
        (n+b.count,c+(b.count as real)*shared_mass(b.left,b.right))
    }
}
pub open spec fn band_rows(bands:Seq<HistoryBand>,p:spec_fn(nat)->real,q:spec_fn(nat)->real,exact:bool)->bool
    decreases bands.len() {
    bands.len()==0 || {
        let prior=bands.drop_last();let start=band_totals(prior).0;let b=bands.last();
        &&& band_rows(prior,p,q,exact)
        &&& b.left>=0real && b.right>=0real
        &&& forall|i:nat| start<=i<start+b.count ==> b.left<=#[trigger] p(i) && b.right<=q(i) &&
            (exact ==> b.left==p(i) && b.right==q(i))
    }
}
proof fn one_history_band(start:nat,k:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,a:real,b:real,exact:bool)
    requires forall|i:nat| start<=i<start+k ==> a<=#[trigger] p(i) && b<=q(i) && (exact ==> a==p(i) && b==q(i)),
    ensures common_total(start+k,p,q)>=common_total(start,p,q)+(k as real)*shared_mass(a,b),
        exact ==> common_total(start+k,p,q)==common_total(start,p,q)+(k as real)*shared_mass(a,b),
    decreases k,
{
    if k>0 {
        let prev=(k-1) as nat;let i=start+prev;
        one_history_band(start,prev,p,q,a,b,exact);
        assert(a<=p(i) && b<=q(i));
        let c=shared_mass(a,b);
        assert(common_total(start+k,p,q)==common_total(i,p,q)+shared_mass(p(i),q(i)));
        assert(c<=shared_mass(p(i),q(i)));
        if exact {assert(a==p(i) && b==q(i));}
        assert((k as real)*c==(prev as real)*c+c) by(nonlinear_arith) requires k==prev+1;
    } else {assert(0real*shared_mass(a,b)==0real) by(nonlinear_arith);}
}
pub proof fn history_band_overlap(bands:Seq<HistoryBand>,p:spec_fn(nat)->real,q:spec_fn(nat)->real,exact:bool)
    requires band_rows(bands,p,q,exact),
    ensures band_totals(bands).1<=common_total(band_totals(bands).0,p,q),
        exact ==> band_totals(bands).1==common_total(band_totals(bands).0,p,q),
    decreases bands.len(),
{
    if bands.len()>0 {
        let prior=bands.drop_last();let b=bands.last();
        history_band_overlap(prior,p,q,exact);
        one_history_band(band_totals(prior).0,b.count,p,q,b.left,b.right,exact);
    }
}
pub proof fn history_band_bound(n:nat,bands:Seq<HistoryBand>,p:spec_fn(nat)->real,q:spec_fn(nat)->real,exact:bool)
    requires band_totals(bands).0<=n,band_rows(bands,p,q,exact),
        forall|i:nat| i<n ==> 0real<=#[trigger] p(i) && 0real<=q(i),
    ensures 1real-common_total(n,p,q)<=1real-band_totals(bands).1,
        exact && band_totals(bands).0==n ==> common_total(n,p,q)==band_totals(bands).1,
{
    history_band_overlap(bands,p,q,exact);
    prefix_mass(band_totals(bands).0,n,p,q);
}
}

verus! {
// Keep the signal, public metadata, absence and every addressed reply intact.
pub open spec fn shift_tick(t:Option<int>,by:int)->Option<int> {
    match t {Some(v)=>Some(v+by),None=>None}
}
pub open spec fn translate_ticks<P>(h:j::History<(P,Option<int>)>,by:int)->j::History<(P,Option<int>)> {
    h.map(|_i:int,r:j::Round<(P,Option<int>)>|j::Round{signal:r.signal,private:r.private,
        public:(r.public.0,shift_tick(r.public.1,by))})
}
pub open spec fn first_tick<P>(h:j::History<(P,Option<int>)>)->Option<int> decreases h.len() {
    if h.len()==0 {None} else if h.first().public.1.is_some() {h.first().public.1} else {first_tick(h.drop_first())}
}
proof fn translated_first<P>(h:j::History<(P,Option<int>)>,by:int)
    ensures first_tick(translate_ticks(h,by))==shift_tick(first_tick(h),by), decreases h.len(),
{
    if h.len()>0 && h.first().public.1.is_none() {
        assert(translate_ticks(h,by).drop_first() =~= translate_ticks(h.drop_first(),by));
        translated_first(h.drop_first(),by);
    }
}
pub open spec fn canonical_ticks<P>(h:j::History<(P,Option<int>)>,anchor:int)->bool {
    first_tick(h)==Some(0int) || (first_tick(h).is_none() && anchor==0)
}
pub proof fn distinct_timed_histories<P>(h:j::History<(P,Option<int>)>,k:j::History<(P,Option<int>)>,a:int,b:int)
    requires canonical_ticks(h,a),canonical_ticks(k,b),translate_ticks(h,a)==translate_ticks(k,b),
    ensures h==k && a==b,
{
    translated_first(h,a);translated_first(k,b);
    assert(a==b);
    assert(translate_ticks(translate_ticks(h,a),-a) =~= h);
    assert(translate_ticks(translate_ticks(k,b),-b) =~= k);
}
}

verus! {
// Only aggregate mass floors and individual caps are known in this group.
pub struct CapacityBand {
    pub count:nat,pub left_floor:real,pub right_floor:real,pub left_cap:real,pub right_cap:real,pub split:nat,
}
pub open spec fn positive_part(x:real)->real {if x>0real {x} else {0real}}
pub open spec fn split_credit(b:CapacityBand,k:nat)->real {
    positive_part(b.left_floor-(k as real)*b.left_cap)+
        positive_part(b.right_floor-((b.count-k) as real)*b.right_cap)
}
pub open spec fn minimum_at(b:CapacityBand)->bool {
    let m=b.split;
    &&& b.left_cap>=0real && b.right_cap>=0real && m<=b.count
    &&& m>0 ==> split_credit(b,m)<=split_credit(b,(m-1) as nat)
    &&& m<b.count ==> split_credit(b,m)<=split_credit(b,m+1)
}
proof fn split_step(b:CapacityBand,k:nat)
    ensures split_credit(b,k+1)==positive_part(b.left_floor-(k as real)*b.left_cap-b.left_cap)+
        positive_part(b.right_floor-((b.count-k) as real)*b.right_cap+b.right_cap),
{
    assert(((k+1) as real)*b.left_cap==(k as real)*b.left_cap+b.left_cap) by(nonlinear_arith);
    assert(((b.count-(k+1)) as real)*b.right_cap==((b.count-k) as real)*b.right_cap-b.right_cap) by(nonlinear_arith);
}
proof fn split_slopes(b:CapacityBand,i:nat,j:nat)
    requires b.left_cap>=0real,b.right_cap>=0real,i<=j<b.count,
    ensures split_credit(b,i+1)-split_credit(b,i)<=split_credit(b,j+1)-split_credit(b,j),
{
    let u=b.left_cap;let v=b.right_cap;let n=b.count;
    let x=|k:nat|b.left_floor-(k as real)*u;let y=|k:nat|b.right_floor-((n-k) as real)*v;
    assert(x(i)>=x(j) && y(i)<=y(j)) by(nonlinear_arith)
        requires i<=j,u>=0real,v>=0real,x(i)==b.left_floor-(i as real)*u,x(j)==b.left_floor-(j as real)*u,
            y(i)==b.right_floor-((n-i) as real)*v,y(j)==b.right_floor-((n-j) as real)*v;
    split_step(b,i);split_step(b,j);
    assert(positive_part(x(i)-u)-positive_part(x(i))<=positive_part(x(j)-u)-positive_part(x(j)));
    assert(positive_part(y(i)+v)-positive_part(y(i))<=positive_part(y(j)+v)-positive_part(y(j)));
}
pub proof fn minimum_split(b:CapacityBand,k:nat)
    requires minimum_at(b),k<=b.count,
    ensures split_credit(b,b.split)<=split_credit(b,k),
    decreases (if k>b.split {k-b.split} else {b.split-k}) as nat,
{
    let m=b.split;
    if k>m {
        let prev=(k-1) as nat;minimum_split(b,prev);split_slopes(b,m,prev);
    } else if k<m {
        minimum_split(b,k+1);split_slopes(b,k,(m-1) as nat);
    }
}
// Partition by which arm assigns more mass. Return the count on the left-
// heavier side and the two contributions to the overlap.
spec fn mass_partition(start:nat,n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real)->(nat,real,real) decreases n {
    if n==0 {(0nat,0real,0real)} else {
        let prev=(n-1) as nat;let i=start+prev;let (k,a,b)=mass_partition(start,prev,p,q);
        if p(i)>q(i) {(k+1,a,b+q(i))} else {(k,a+p(i),b)}
    }
}
proof fn partition_capacity(start:nat,n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,u:real,v:real)
    requires forall|i:nat| start<=i<start+n ==> 0real<=#[trigger] p(i)<=u && 0real<=q(i)<=v,
    ensures ({
        let (k,a,b)=mass_partition(start,n,p,q);
        &&& k<=n && a>=0real && b>=0real
        &&& sum(start+n,p)-sum(start,p)<=a+(k as real)*u
        &&& sum(start+n,q)-sum(start,q)<=b+((n-k) as real)*v
        &&& common_total(start+n,p,q)==common_total(start,p,q)+a+b
    }), decreases n,
{
    if n>0 {
        let prev=(n-1) as nat;let i=start+prev;let (k,a,b)=mass_partition(start,prev,p,q);
        partition_capacity(start,prev,p,q,u,v);
        assert(0real<=p(i)<=u && 0real<=q(i)<=v);
        assert(common_total(start+n,p,q)==common_total(i,p,q)+shared_mass(p(i),q(i)));
        assert(((k+1) as real)*u==(k as real)*u+u) by(nonlinear_arith);
        assert(((n-k) as real)*v==((prev-k) as real)*v+v) by(nonlinear_arith) requires n==prev+1;
    } else {assert(0real*u==0real && 0real*v==0real) by(nonlinear_arith);}
}
pub open spec fn capacity_totals(rows:Seq<CapacityBand>)->(nat,real) decreases rows.len() {
    if rows.len()==0 {(0nat,0real)} else {
        let (start,c)=capacity_totals(rows.drop_last());(start+rows.last().count,c+split_credit(rows.last(),rows.last().split))
    }
}
pub open spec fn capacity_rows(rows:Seq<CapacityBand>,p:spec_fn(nat)->real,q:spec_fn(nat)->real)->bool
    decreases rows.len() {
    rows.len()==0 || {
        let prev=rows.drop_last();let start=capacity_totals(prev).0;let b=rows.last();let end=start+b.count;
        &&& capacity_rows(prev,p,q)
        &&& sum(end,p)-sum(start,p)>=b.left_floor && sum(end,q)-sum(start,q)>=b.right_floor
        &&& forall|i:nat| start<=i<end ==> 0real<=#[trigger] p(i)<=b.left_cap && 0real<=q(i)<=b.right_cap
        &&& minimum_at(b)
    }
}
pub proof fn capacity_overlap(rows:Seq<CapacityBand>,p:spec_fn(nat)->real,q:spec_fn(nat)->real)
    requires capacity_rows(rows,p,q),
    ensures capacity_totals(rows).1<=common_total(capacity_totals(rows).0,p,q), decreases rows.len(),
{
    if rows.len()>0 {
        let prev=rows.drop_last();let start=capacity_totals(prev).0;let b=rows.last();
        capacity_overlap(prev,p,q);partition_capacity(start,b.count,p,q,b.left_cap,b.right_cap);
        let (k,a,c)=mass_partition(start,b.count,p,q);
        minimum_split(b,k);
        assert(split_credit(b,k)<=a+c);
    }
}
}

verus! {
// A bound on an observable's probability also bounds every complete
// history producing that value, even if the remaining observations depend on it.
pub proof fn cap_from_projection(n:nat,p:spec_fn(nat)->real,observable:spec_fn(nat)->nat,
    start:nat,width:nat,cap:real)
    requires start+width<=n,forall|i:nat| i<n ==> 0real<=#[trigger] p(i),
        forall|i:nat| start<=i<start+width ==> projected_mass(n,p,observable,#[trigger] observable(i))<=cap,
    ensures forall|i:nat| start<=i<start+width ==> #[trigger] p(i)<=cap,
{
    assert forall|i:nat| start<=i<start+width implies #[trigger] p(i)<=cap by {atom_in_projection(n,p,observable,i);}
}
}

verus! {
spec fn ticket_window(n:nat,p:spec_fn(nat)->real,ticket:spec_fn(nat)->nat,lo:nat,k:nat)->real {
    event_mass(n,p,|i:nat|lo<=ticket(i)<lo+k)
}
proof fn ticket_window_step(n:nat,p:spec_fn(nat)->real,ticket:spec_fn(nat)->nat,lo:nat,k:nat)
    ensures ticket_window(n,p,ticket,lo,k+1)==ticket_window(n,p,ticket,lo,k)+projected_mass(n,p,ticket,lo+k),
        ticket_window(n,p,ticket,lo,0)==0real, decreases n,
{if n>0 {ticket_window_step((n-1) as nat,p,ticket,lo,k);}}
proof fn ticket_window_cap(n:nat,p:spec_fn(nat)->real,ticket:spec_fn(nat)->nat,lo:nat,k:nat,cap:real)
    requires forall|z:nat| lo<=z<lo+k ==> #[trigger] projected_mass(n,p,ticket,z)<=cap,
    ensures ticket_window(n,p,ticket,lo,k)<=(k as real)*cap, decreases k,
{
    if k>0 {
        let prev=(k-1) as nat;
        ticket_window_cap(n,p,ticket,lo,prev,cap);ticket_window_step(n,p,ticket,lo,prev);
        assert((k as real)*cap==(prev as real)*cap+cap) by(nonlinear_arith) requires k==prev+1;
    } else {ticket_window_step(n,p,ticket,lo,0);assert(0real*cap==0real) by(nonlinear_arith);}
}
// A history may have many internal executions. Bound their total using
// the original ticket probabilities, even when lateness depends on the ticket.
pub proof fn ticket_cap_for_history(n:nat,p:spec_fn(nat)->real,ticket:spec_fn(nat)->nat,
    matches:spec_fn(nat)->bool,lo:nat,k:nat,cap:real)
    requires forall|i:nat| i<n ==> 0real<=#[trigger] p(i) && (p(i)>0real && matches(i) ==> lo<=ticket(i)<lo+k),
        forall|z:nat| lo<=z<lo+k ==> #[trigger] projected_mass(n,p,ticket,z)<=cap,
    ensures event_mass(n,p,matches)<=(k as real)*cap,
{
    let fits=|i:nat|lo<=ticket(i)<lo+k;
    sum_order(n,|i:nat|if matches(i) {p(i)} else {0real},|i:nat|if fits(i) {p(i)} else {0real});
    ticket_window_cap(n,p,ticket,lo,k,cap);
}
}

verus! {
// One nominated complete history per ticket. The arms may fail to follow
// those histories on different tickets and for different reasons.
pub proof fn ticket_band_credit(b:CapacityBand)
    requires b.count>0,b.left_cap<=1real/(b.count as real),b.right_cap<=1real/(b.count as real),b.split<=b.count,
    ensures split_credit(b,b.split)>=positive_part(b.left_floor+b.right_floor-1real),
{
    let k=b.split;let n=b.count;let u=b.left_cap;let v=b.right_cap;
    assert((k as real)*u+((n-k) as real)*v<=1real) by(nonlinear_arith)
        requires n>0,k<=n,u<=1real/(n as real),v<=1real/(n as real);
}
}

verus! {
// The same predeclared group is indexed first in each original law.
// Audits may sample different members and have different trial counts.
pub struct GroupAudit {pub tree:Tree<bool>,pub trials:nat,pub cutoff:int,pub inflation:real}
pub open spec fn outside(k:nat,p:spec_fn(nat)->real)->real {1real-sum(k,p)}
pub open spec fn audit_miss(a:GroupAudit,k:nat,p:spec_fn(nat)->real)->real {
    positive_part(outside(k,p)-a.inflation)
}
pub open spec fn group_sampling(a:GroupAudit,k:nat,p:spec_fn(nat)->real)->bool {
    0real<=a.inflation<=1real && sample_law(a.tree,seq![],a.trials,audit_miss(a,k,p))
}
pub open spec fn group_tail(a:GroupAudit,k:nat,p:spec_fn(nat)->real)->bool {
    mismatch_tail(a.tree,seq![],a.trials,a.cutoff)<=binomial_cdf(a.trials,a.cutoff,audit_miss(a,k,p))
}
pub open spec fn group_slot_tail(a:GroupAudit,k:nat,p:spec_fn(nat)->real)->bool {
    mismatch_tail(complete_slots(a.tree),seq![],a.trials,a.cutoff)<=binomial_cdf(a.trials,a.cutoff,audit_miss(a,k,p))
}
pub proof fn separate_group_audits(n:nat,k:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    cap:spec_fn(nat)->real,left:GroupAudit,right:GroupAudit)
    requires k<=n,sum(n,p)==1real,sum(n,q)==1real,
        forall|i:nat| i<n ==> 0real<=#[trigger] p(i) && 0real<=q(i),
        forall|i:nat| i<k ==> p(i)<=#[trigger] cap(i) && q(i)<=cap(i),
        group_sampling(left,k,p) || group_monitoring(left,k,p),group_sampling(right,k,q) || group_monitoring(right,k,q),
    ensures 1real-common_total(n,p,q)<=audit_miss(left,k,p)+left.inflation+audit_miss(right,k,q)+right.inflation+sum(k,cap)-1real,
        group_sampling(left,k,p) ==> group_tail(left,k,p),group_sampling(right,k,q) ==> group_tail(right,k,q),
        anytime_group(left,k,p),anytime_group(right,k,q),group_slot_tail(left,k,p),group_slot_tail(right,k,q),
{
    prefix_mass(k,n,p,q);shared_ceiling(k,p,q,cap);
    assert forall|i:nat| i<k implies 0real<=#[trigger] q(i) by {assert(0real<=p(i) && 0real<=q(i));}
    nonnegative_terms(k,p);nonnegative_terms(k,q);
    group_crossing(left,k,p);group_crossing(right,k,q);
    if group_sampling(left,k,p) {paired_sample_tail(left.tree,seq![],left.trials,left.cutoff,audit_miss(left,k,p));}
    if group_sampling(right,k,q) {paired_sample_tail(right.tree,seq![],right.trials,right.cutoff,audit_miss(right,k,q));}
}
}

verus! {
// A zero-arity node closes a sequential audit without another attempt.
pub open spec fn monitor_law(t:Tree<bool>,node:Node,n:nat,p:real)->bool decreases n {
    let m=(t.arity)(node);
    n>0 && m>0 ==> {
        &&& sum(m,|j:nat|(t.mass)(node,j))==1real
        &&& forall|j:nat| j<m ==> 0real<=#[trigger] (t.mass)(node,j)
        &&& event_mass(m,|j:nat|(t.mass)(node,j),|j:nat|(t.coin)(node,j))>=p
        &&& forall|j:nat| j<m && #[trigger] (t.mass)(node,j)>0real ==>
            monitor_law(t,node.push(j),(n-1) as nat,p)
    }
}
pub proof fn fixed_monitor(t:Tree<bool>,node:Node,n:nat,p:real)
    requires sample_law(t,node,n,p),
    ensures monitor_law(t,node,n,p), decreases n,
{
    if n>0 && (t.arity)(node)>0 {
        assert forall|j:nat| j<(t.arity)(node) && #[trigger] (t.mass)(node,j)>0real implies
            monitor_law(t,node.push(j),(n-1) as nat,p) by {fixed_monitor(t,node.push(j),(n-1) as nat,p);}
    }
}
pub open spec fn group_monitoring(a:GroupAudit,k:nat,p:spec_fn(nat)->real)->bool {
    0real<=a.inflation<=1real && monitor_law(a.tree,seq![],a.trials,audit_miss(a,k,p))
}
// Start at the arm's allocated error probability. Crossing one rejects
// the candidate miss probability at any prefix, including the current one.
pub open spec fn crossing(t:Tree<bool>,p:real,stake:real,n:nat)->spec_fn(Node,real)->real decreases n {
    if n==0 {|_:Node,capital:real|if capital>=1real {1real} else {0real}} else {
        let next=crossing(t,p,stake,(n-1) as nat);
        |node:Node,capital:real|if capital>=1real {1real} else {
            avg((t.arity)(node),|j:nat|(t.mass)(node,j),|j:nat|next(node.push(j),
                capital*(if (t.coin)(node,j) {1real-stake*(1real-p)} else {1real+stake*p})))
        }
    }
}
#[verifier::auto_ext_equal(assert, ensures)]
pub proof fn anytime_crossing(t:Tree<bool>,node:Node,n:nat,p:real,stake:real,capital:real)
    requires monitor_law(t,node,n,p),0real<=p<=1real,0real<=stake<=1real,capital>=0real,
    ensures crossing(t,p,stake,n)(node,capital)<=capital,decreases n,
{
    reveal_with_fuel(crossing,2);
    if n>0 && capital<1real && (t.arity)(node)>0 {
        let m=(t.arity)(node);let w=|j:nat|(t.mass)(node,j);let bad=|j:nat|(t.coin)(node,j);
        let b=capital*(1real-stake*(1real-p));let g=capital*(1real+stake*p);
        let prev=(n-1) as nat;let next=crossing(t,p,stake,prev);
        let x=|j:nat|next(node.push(j),if bad(j) {b} else {g});
        assert(0real<=b<=g) by(nonlinear_arith) requires 0real<=stake<=1real,0real<=p<=1real,capital>=0real,
            b==capital*(1real-stake*(1real-p)),g==capital*(1real+stake*p);
        assert forall|j:nat| j<m implies 0real<=#[trigger] w(j) && (w(j)>0real ==> x(j)<=if bad(j) {b} else {g}) by {
            if w(j)>0real {anytime_crossing(t,node.push(j),prev,p,stake,if bad(j) {b} else {g});}
        }
        assert(x =~= (|j:nat|next(node.push(j),capital*(if (t.coin)(node,j) {1real-stake*(1real-p)} else {1real+stake*p}))));
        two_rewards(m,w,bad,x,g,b);
        let miss=event_mass(m,w,bad);
        assert((1real-miss)*g+miss*b<=capital) by(nonlinear_arith)
            requires miss>=p,stake>=0real,capital>=0real,b==capital*(1real-stake*(1real-p)),g==capital*(1real+stake*p);
    }
}
pub open spec fn anytime_group(a:GroupAudit,k:nat,p:spec_fn(nat)->real)->bool {
    forall|alpha:real,stake:real| 0real<alpha<1real && 0real<stake<=1real ==>
        #[trigger] crossing(a.tree,audit_miss(a,k,p),stake,a.trials)(seq![],alpha)<=alpha
}
pub proof fn group_crossing(a:GroupAudit,k:nat,p:spec_fn(nat)->real)
    requires group_sampling(a,k,p) || group_monitoring(a,k,p),0real<=sum(k,p)<=1real,
    ensures anytime_group(a,k,p),group_slot_tail(a,k,p),
{
    let prob=audit_miss(a,k,p);
    if group_sampling(a,k,p) {fixed_monitor(a.tree,seq![],a.trials,prob);}
    finite_slot_tail(a.tree,a.trials,prob,a.cutoff);
    assert forall|alpha:real,stake:real| 0real<alpha<1real && 0real<stake<=1real implies
        #[trigger] crossing(a.tree,prob,stake,a.trials)(seq![],alpha)<=alpha by {
        anytime_crossing(a.tree,seq![],a.trials,prob,stake,alpha);
    }
}
}

verus! {
// One row per distinct complete history, with zero floors allowed on omitted rows.
pub open spec fn atom_floors(n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    l:spec_fn(nat)->real,r:spec_fn(nat)->real)->bool {
    forall|i:nat| i<n ==> l(i)<=#[trigger] p(i) && r(i)<=q(i)
}
pub proof fn atom_overlap(n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    l:spec_fn(nat)->real,r:spec_fn(nat)->real)
    requires atom_floors(n,p,q,l,r),
    ensures common_total(n,l,r)<=common_total(n,p,q), decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        assert forall|j:nat| j<i implies l(j)<=#[trigger] p(j) && r(j)<=q(j) by {
            assert(l(j)<=p(j) && r(j)<=q(j));
        }
        atom_overlap(i,p,q,l,r);
        assert(l(i)<=p(i) && r(i)<=q(i));
        assert(shared_mass(l(i),r(i))<=shared_mass(p(i),q(i)));
    }
}
}

verus! {
// At the first activation node, start a test selected from that prefix.
// The prefix probability tree may include all information available to selection.
pub struct Discovery {
    pub active:spec_fn(Node)->bool,
    pub audit:spec_fn(Node)->Tree<bool>,
    pub miss:spec_fn(Node)->real,
}
pub open spec fn discovery_trial(d:Discovery,node:Node,n:nat,stake:real,alpha:real)->real {
    crossing((d.audit)(node),(d.miss)(node),stake,n)(seq![],alpha)
}
pub open spec fn discovery_risk<C>(t:Tree<C>,d:Discovery,n:nat,stake:real,alpha:real)->spec_fn(Node)->real
    decreases n,
{
    if n==0 {|node:Node|if (d.active)(node) {discovery_trial(d,node,0,stake,alpha)} else {0real}}
    else {
        let next=discovery_risk(t,d,(n-1) as nat,stake,alpha);
        |node:Node|if (d.active)(node) {discovery_trial(d,node,n,stake,alpha)} else {
            avg((t.arity)(node),|i:nat|(t.mass)(node,i),|i:nat|next(node.push(i)))
        }
    }
}
pub open spec fn discovery_law<C>(t:Tree<C>,d:Discovery,node:Node,n:nat)->bool decreases n {
    if (d.active)(node) {
        0real<=(d.miss)(node)<=1real && monitor_law((d.audit)(node),seq![],n,(d.miss)(node))
    } else {
        let m=(t.arity)(node);
        n>0 && m>0 ==> {
            &&& 0real<=sum(m,|j:nat|(t.mass)(node,j))<=1real
            &&& forall|j:nat| j<m ==> 0real<=#[trigger] (t.mass)(node,j)
            &&& forall|j:nat| j<m && #[trigger] (t.mass)(node,j)>0real ==>
                discovery_law(t,d,node.push(j),(n-1) as nat)
        }
    }
}
#[verifier::auto_ext_equal(assert, ensures)]
pub proof fn discovery_crossing<C>(t:Tree<C>,d:Discovery,node:Node,n:nat,stake:real,alpha:real)
    requires discovery_law(t,d,node,n),0real<=stake<=1real,0real<alpha<1real,
    ensures discovery_risk(t,d,n,stake,alpha)(node)<=alpha, decreases n,
{
    reveal_with_fuel(discovery_risk,2);
    if (d.active)(node) {
        anytime_crossing((d.audit)(node),seq![],n,(d.miss)(node),stake,alpha);
    } else if n>0 && (t.arity)(node)>0 {
        let prev=(n-1) as nat;let next=discovery_risk(t,d,prev,stake,alpha);
        let m=(t.arity)(node);let w=|j:nat|(t.mass)(node,j);
        let x=|j:nat|next(node.push(j));let z=|_:nat|0real;
        assert forall|j:nat| j<m implies 0real<=#[trigger] w(j) && (w(j)>0real ==> x(j)<=alpha) by {
            if w(j)>0real {discovery_crossing(t,d,node.push(j),prev,stake,alpha);}
        }
        assert((|j:nat|w(j)*z(j)) =~= (|j:nat|w(j)*0real));
        weighted(m,w,x,z,z,alpha);zero(m,w);
        assert(sum(m,w)*alpha<=alpha) by(nonlinear_arith) requires sum(m,w)<=1real,alpha>=0real;
        assert(avg(m,w,x)<=alpha);
    }
}
}

verus! {
// An inconclusive capture is a miss on the same attempt. Erasure can
// depend on the entire reached history and the current latent outcome.
pub open spec fn erased_audit(t:Tree<bool>,erase:spec_fn(Node,nat)->bool)->Tree<bool> {
    Tree{arity:t.arity,mass:t.mass,coin:|node:Node,j:nat|(t.coin)(node,j) || erase(node,j)}
}
proof fn erasure_mass(n:nat,w:spec_fn(nat)->real,miss:spec_fn(nat)->bool,erase:spec_fn(nat)->bool)
    requires forall|i:nat| i<n ==> 0real<=#[trigger] w(i),
    ensures event_mass(n,w,miss)<=event_mass(n,w,|i:nat|miss(i) || erase(i)), decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        erasure_mass(i,w,miss,erase);
        assert(w(i)>=0real);
    }
}
#[verifier::auto_ext_equal(assert, ensures)]
pub proof fn erasure_law(t:Tree<bool>,node:Node,n:nat,p:real,erase:spec_fn(Node,nat)->bool,fixed:bool)
    requires if fixed {sample_law(t,node,n,p)} else {monitor_law(t,node,n,p)},
    ensures ({
        let recorded=erased_audit(t,erase);
        if fixed {sample_law(recorded,node,n,p)} else {monitor_law(recorded,node,n,p)}
    }), decreases n,
{
    let m=(t.arity)(node);
    if n>0 && (fixed || m>0) {
        let recorded=erased_audit(t,erase);
        let miss=|j:nat|(t.coin)(node,j);let lost=|j:nat|erase(node,j);
        erasure_mass(m,|j:nat|(t.mass)(node,j),miss,lost);
        assert((|j:nat|(recorded.coin)(node,j)) =~= (|j:nat|miss(j) || lost(j)));
        assert forall|j:nat| j<m && #[trigger] (t.mass)(node,j)>0real implies
            (if fixed {sample_law(recorded,node.push(j),(n-1) as nat,p)}
              else {monitor_law(recorded,node.push(j),(n-1) as nat,p)}) by {
            erasure_law(t,node.push(j),(n-1) as nat,p,erase,fixed);
        }
    }
}
}

verus! {
pub open spec fn repeat_factor(n:nat,f:real)->real decreases n {
    if n==0 {1real} else {repeat_factor((n-1) as nat,f)*f}
}
proof fn factor_order(n:nat,k:nat,f:real)
    requires k<=n,0real<=f,
    ensures repeat_factor(n,f)>=0real,repeat_factor(k,f)>=0real,
        f<=1real ==> repeat_factor(n,f)<=repeat_factor(k,f),
        f>=1real ==> repeat_factor(n,f)>=repeat_factor(k,f), decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        factor_order(i,if k<n {k} else {i},f);
        let x=repeat_factor(i,f);
        assert(x*f>=0real && (f<=1real ==> x*f<=x) && (f>=1real ==> x*f>=x))
            by(nonlinear_arith) requires x>=0real,f>=0real;
    }
}
// Completeness and order of the saved records need not be known. Each
// credited hit needs its own witness in the underlying stopped prefix.
pub proof fn sparse_capital(attempts:nat,hits:nat,upper:nat,credited:nat,stake:real,p:real)
    requires credited<=hits<=attempts<=upper,0real<=stake<=1real,0real<=p<=1real,
    ensures ({
        let hit=1real+stake*p;let miss=1real-stake*(1real-p);
        repeat_factor(credited,hit)*repeat_factor((upper-credited) as nat,miss)
            <=repeat_factor(hits,hit)*repeat_factor((attempts-hits) as nat,miss)
    }),
{
    let hit=1real+stake*p;let miss=1real-stake*(1real-p);
    assert(hit>=1real && 0real<=miss<=1real) by(nonlinear_arith)
        requires hit==1real+stake*p,miss==1real-stake*(1real-p),0real<=stake<=1real,0real<=p<=1real;
    factor_order(hits,credited,hit);
    let m=(upper-credited) as nat;let a=(attempts-hits) as nat;
    factor_order(m,a,miss);
    let x=repeat_factor(credited,hit);let y=repeat_factor(hits,hit);
    let u=repeat_factor(m,miss);let v=repeat_factor(a,miss);
    assert(x*u<=y*v) by(nonlinear_arith) requires 0real<=x<=y,0real<=u<=v;
}
}

verus! {
// Below the first stop every remaining slot in the public budget is a miss.
pub open spec fn open_prefix(t:Tree<bool>,node:Node)->bool decreases node.len() {
    node.len()==0 || (open_prefix(t,node.drop_last()) && (t.arity)(node.drop_last())>0)
}
pub open spec fn complete_slots(t:Tree<bool>)->Tree<bool> {
    let active=|node:Node|open_prefix(t,node) && (t.arity)(node)>0;
    Tree{arity:|node:Node|if active(node) {(t.arity)(node)} else {1nat},
        mass:|node:Node,j:nat|if active(node) {(t.mass)(node,j)} else if j==0 {1real} else {0real},
        coin:|node:Node,j:nat|!active(node) || (t.coin)(node,j)}
}
pub proof fn slot_law(t:Tree<bool>,node:Node,n:nat,p:real)
    requires 0real<=p<=1real,open_prefix(t,node) ==> monitor_law(t,node,n,p),
    ensures sample_law(complete_slots(t),node,n,p), decreases n,
{
    reveal_with_fuel(sum,3);
    let c=complete_slots(t);
    if n>0 {
        let active=open_prefix(t,node) && (t.arity)(node)>0;
        let m=(c.arity)(node);
        if active {
            assert((|j:nat|(c.mass)(node,j)) =~= (|j:nat|(t.mass)(node,j)));
            assert((|j:nat|(c.coin)(node,j)) =~= (|j:nat|(t.coin)(node,j)));
        } else {
            assert(m==1 && (c.mass)(node,0)==1real && (c.coin)(node,0));
        }
        assert forall|j:nat| j<m && #[trigger] (c.mass)(node,j)>0real implies
            sample_law(c,node.push(j),(n-1) as nat,p) by {
            assert(node.push(j).drop_last() =~= node);
            assert(open_prefix(t,node.push(j))==active);
            slot_law(t,node.push(j),(n-1) as nat,p);
        }
    }
}
pub proof fn finite_slot_tail(t:Tree<bool>,n:nat,p:real,k:int)
    requires 0real<=p<=1real,monitor_law(t,seq![],n,p),
    ensures mismatch_tail(complete_slots(t),seq![],n,k)<=binomial_cdf(n,k,p),
{
    slot_law(t,seq![],n,p);
    paired_sample_tail(complete_slots(t),seq![],n,k,p);
}
}

verus! {
// One arm of a campaign. Transaction commits serialize reservations;
// the corresponding processes can reach execution in any order or never.
pub enum CampaignEvent { Commit, Start(nat), NoChange }
pub open spec fn started_slots(slots:Seq<bool>)->nat decreases slots.len() {
    if slots.len()==0 {0} else {started_slots(slots.drop_last())+if slots.last() {1nat} else {0nat}}
}
proof fn first_start(slots:Seq<bool>,i:nat)
    requires i<slots.len(),!slots[i as int],
    ensures started_slots(slots.update(i as int,true))==started_slots(slots)+1, decreases slots.len(),
{
    let updated=slots.update(i as int,true);
    if i+1==slots.len() {
        assert(updated.drop_last() =~= slots.drop_last());
    } else {
        assert(updated.drop_last() =~= slots.drop_last().update(i as int,true));
        first_start(slots.drop_last(),i);
    }
}
pub open spec fn campaign_prefix(events:Seq<CampaignEvent>,budget:nat)->(Seq<bool>,nat) decreases events.len() {
    if events.len()==0 {(seq![],0)} else {
        let (slots,starts)=campaign_prefix(events.drop_last(),budget);
        match events.last() {
            CampaignEvent::Commit if slots.len()<budget => (slots.push(false),starts),
            CampaignEvent::Start(id) if 0<id<=slots.len() && !slots[id as int-1] =>
                (slots.update(id as int-1,true),starts+1),
            _ => (slots,starts),
        }
    }
}
pub proof fn campaign_bound(events:Seq<CampaignEvent>,budget:nat)
    ensures ({
        let (slots,starts)=campaign_prefix(events,budget);
        starts==started_slots(slots) && starts<=slots.len()<=budget
    }), decreases events.len(),
{
    if events.len()>0 {
        let prev=events.drop_last();campaign_bound(prev,budget);
        let (slots,starts)=campaign_prefix(prev,budget);
        match events.last() {
            CampaignEvent::Commit if slots.len()<budget => {
                assert(slots.push(false).drop_last() =~= slots);
            },
            CampaignEvent::Start(id) if 0<id<=slots.len() && !slots[id as int-1] => {
                first_start(slots,(id-1) as nat);
                started_range(slots.update(id as int-1,true));
            },
            _=>{},
        }
    }
}
proof fn started_range(slots:Seq<bool>)
    ensures started_slots(slots)<=slots.len(), decreases slots.len(),
{ if slots.len()>0 { started_range(slots.drop_last()); } }
}

verus! {
// The original branch carries the entire stopped history. Its certificate
// can list a set of possibilities or decline to certify anything.
pub struct Enclosure<H> {
    pub truth:spec_fn(Node,nat)->H,
    pub possible:spec_fn(Node,nat)->Set<H>,
    pub group:Set<H>,
}
pub open spec fn enclosure_hit<H>(c:Enclosure<H>,node:Node,j:nat)->bool {
    let choices=(c.possible)(node,j);
    choices!=Set::<H>::empty() && choices.subset_of(c.group)
}
pub open spec fn enclosure_sound<H>(t:Tree<bool>,c:Enclosure<H>,node:Node,n:nat)->bool decreases n {
    forall|j:nat| n>0 && j<(t.arity)(node) && #[trigger] (t.mass)(node,j)>0real ==> {
        &&& enclosure_hit(c,node,j) ==> {
            let h=(c.truth)(node,j);
            &&& (c.possible)(node,j).contains(h)
            &&& (t.coin)(node,j)==!c.group.contains(h)
        }
        &&& enclosure_sound(t,c,node.push(j),(n-1) as nat)
    }
}
proof fn enclosure_mass<H>(t:Tree<bool>,c:Enclosure<H>,node:Node,k:nat,n:nat)
    requires 0<n,k<=(t.arity)(node),enclosure_sound(t,c,node,n),
        forall|j:nat| j<k ==> 0real<=#[trigger] (t.mass)(node,j),
    ensures event_mass(k,|j:nat|(t.mass)(node,j),|j:nat|(t.coin)(node,j))<=
        event_mass(k,|j:nat|(t.mass)(node,j),|j:nat|!enclosure_hit(c,node,j)), decreases k,
{
    if k>0 {
        let i=(k-1) as nat;enclosure_mass(t,c,node,i,n);
        if (t.mass)(node,i)>0real && enclosure_hit(c,node,i) {
            let h=(c.truth)(node,i);assert((c.possible)(node,i).contains(h));
            assert(c.group.contains(h));
        }
    }
}
pub open spec fn enclosure_tree<H>(t:Tree<bool>,c:Enclosure<H>)->Tree<bool> {
    Tree{arity:t.arity,mass:t.mass,coin:|node:Node,j:nat|!enclosure_hit(c,node,j)}
}
pub proof fn enclosure_law<H>(t:Tree<bool>,c:Enclosure<H>,node:Node,n:nat,p:real,fixed:bool)
    requires enclosure_sound(t,c,node,n),if fixed {sample_law(t,node,n,p)} else {monitor_law(t,node,n,p)},
    ensures ({
        let recorded=enclosure_tree(t,c);
        if fixed {sample_law(recorded,node,n,p)} else {monitor_law(recorded,node,n,p)}
    }), decreases n,
{
    let m=(t.arity)(node);
    if n>0 && (fixed || m>0) {
        let recorded=enclosure_tree(t,c);enclosure_mass(t,c,node,m,n);
        assert((|j:nat|(recorded.coin)(node,j)) =~= (|j:nat|!enclosure_hit(c,node,j)));
        assert forall|j:nat| j<m && #[trigger] (t.mass)(node,j)>0real implies
            (if fixed {sample_law(recorded,node.push(j),(n-1) as nat,p)}
             else {monitor_law(recorded,node.push(j),(n-1) as nat,p)}) by {
            enclosure_law(t,c,node.push(j),(n-1) as nat,p, fixed);
        }
    }
}
}

verus! {
pub open spec fn enclosed_group<H>(a:GroupAudit,c:Enclosure<H>)->GroupAudit {
    GroupAudit{tree:enclosure_tree(a.tree,c),trials:a.trials,cutoff:a.cutoff,inflation:a.inflation}
}
pub proof fn enclosed_group_audit<H>(a:GroupAudit,c:Enclosure<H>,k:nat,p:spec_fn(nat)->real)
    requires enclosure_sound(a.tree,c,seq![],a.trials),
    ensures group_sampling(a,k,p) ==> group_sampling(enclosed_group(a,c),k,p),
        group_monitoring(a,k,p) ==> group_monitoring(enclosed_group(a,c),k,p),
{
    let miss=audit_miss(a,k,p);
    if group_sampling(a,k,p) {enclosure_law(a.tree,c,seq![],a.trials,miss,true);}
    if group_monitoring(a,k,p) {enclosure_law(a.tree,c,seq![],a.trials,miss,false);}
}
}

verus! {
// p and q dominate scaled conditional laws on the same complete histories.
// Subprobability components are sufficient, including zero-mass groups.
pub open spec fn group_components(k:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    l:real,r:real,a:spec_fn(nat)->real,b:spec_fn(nat)->real)->bool decreases k {
    &&& l>=0real && r>=0real
    &&& k>0 ==> {
        let i=(k-1) as nat;
        &&& group_components(i,p,q,l,r,a,b)
        &&& 0real<=a(i) && l*a(i)<=p(i) && 0real<=b(i) && r*b(i)<=q(i)
    }
}
pub proof fn component_overlap(k:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    l:real,r:real,a:spec_fn(nat)->real,b:spec_fn(nat)->real)
    requires group_components(k,p,q,l,r,a,b),
    ensures shared_mass(l,r)*common_total(k,a,b)<=common_total(k,p,q), decreases k,
{
    if k>0 {
        let i=(k-1) as nat;let f=shared_mass(l,r);let m=shared_mass(a(i),b(i));
        component_overlap(i,p,q,l,r,a,b);
        assert(0real<=a(i) && l*a(i)<=p(i) && 0real<=b(i) && r*b(i)<=q(i));
        assert(f*m<=l*a(i) && f*m<=r*b(i)) by(nonlinear_arith)
            requires 0real<=f<=l,f<=r,0real<=m<=a(i),m<=b(i);
        let old=common_total(i,a,b);
        assert(common_total(k,a,b)==old+m);
        assert(common_total(k,p,q)==common_total(i,p,q)+shared_mass(p(i),q(i)));
        assert(f*(old+m)==f*old+f*m) by(nonlinear_arith);
    } else {assert(shared_mass(l,r)*0real==0real) by(nonlinear_arith);}
}
// Both arms always report the same two-tick enclosure, at any exact TV d.
pub proof fn unresolved_two_ticks(d:real)
    requires 0real<=d<=1real,
    ensures ({
        let a=|i:nat|if i==0 {1real} else {0real};
        let b=|i:nat|if i==0 {1real-d} else {d};
        &&& sum(2,a)==1real && sum(2,b)==1real
        &&& 1real-common_total(2,a,b)==d
        &&& event_mass(2,a,|i:nat|i==0)-event_mass(2,b,|i:nat|i==0)==d
    }),
{reveal_with_fuel(sum,3);}
}

verus! {
// Each arm credits only actual histories nominated by that arm's ticket.
// The two arms may use different maps, repeat histories, or drop tickets.
pub open spec fn ticket_rows(n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    a:spec_fn(nat)->real,b:spec_fn(nat)->real,u:spec_fn(nat)->real,v:spec_fn(nat)->real)->bool decreases n {
    n==0 || {
        let i=(n-1) as nat;
        &&& ticket_rows(i,p,q,a,b,u,v)
        &&& 0real<=u(i)<=a(i) && u(i)<=p(i)
        &&& 0real<=v(i)<=b(i) && v(i)<=q(i)
    }
}
pub proof fn ticket_overlap(n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    a:spec_fn(nat)->real,b:spec_fn(nat)->real,u:spec_fn(nat)->real,v:spec_fn(nat)->real)
    requires ticket_rows(n,p,q,a,b,u,v),
    ensures common_total(n,a,b)-(sum(n,a)-sum(n,u))-(sum(n,b)-sum(n,v))<=common_total(n,p,q),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;ticket_overlap(i,p,q,a,b,u,v);
        assert(shared_mass(a(i),b(i))-(a(i)-u(i))-(b(i)-v(i))<=shared_mass(p(i),q(i)));
    }
}
pub proof fn mapped_ticket_cap(m:nat,w:spec_fn(nat)->real,accepted:spec_fn(nat)->real,
    nominee:spec_fn(nat)->nat,history:nat)
    requires forall|j:nat| j<m ==> 0real<=#[trigger] accepted(j)<=w(j),
    ensures projected_mass(m,accepted,nominee,history)<=projected_mass(m,w,nominee,history), decreases m,
{
    if m>0 {let j=(m-1) as nat;mapped_ticket_cap(j,w,accepted,nominee,history);assert(accepted(j)<=w(j));}
}
}

verus! {
// Credited tickets must nominate the same full history in both arms.
// The one-sided excess is needed only on the indexed eligible tickets.
pub open spec fn relative_tickets(m:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    u:spec_fn(nat)->real,v:spec_fn(nat)->real)->bool decreases m {
    m==0 || {
        let i=(m-1) as nat;
        &&& relative_tickets(i,p,q,u,v)
        &&& 0real<=u(i)<=p(i) && 0real<=v(i)<=q(i)
    }
}
pub proof fn relative_ticket_credit(m:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    u:spec_fn(nat)->real,v:spec_fn(nat)->real)
    requires relative_tickets(m,p,q,u,v),
    ensures sum(m,u)+sum(m,v)-sum(m,p)-excess(m,q,p)<=common_total(m,u,v),decreases m,
{
    if m>0 {
        let i=(m-1) as nat;relative_ticket_credit(i,p,q,u,v);
        assert(u(i)+v(i)-p(i)-increase(q(i),p(i))<=shared_mass(u(i),v(i)));
    }
}
// Projection through one common nomination map can only increase the shared
// mass; actual history laws may also contain any uncredited branches.
pub open spec fn relative_history_budget(n:nat,m:nat,nominee:spec_fn(nat)->nat,
    u:spec_fn(nat)->real,v:spec_fn(nat)->real,l:spec_fn(nat)->real,r:spec_fn(nat)->real)->bool {
    let w=|j:nat|shared_mass(u(j),v(j));
    &&& forall|j:nat| j<m ==> 0real<=w(j) && #[trigger] nominee(j)<n
    &&& forall|i:nat| i<n ==> 0real<=l(i) && 0real<=r(i) &&
            #[trigger] projected_mass(m,w,nominee,i)<=l(i) && projected_mass(m,w,nominee,i)<=r(i)
}
pub proof fn relative_history_overlap(n:nat,m:nat,nominee:spec_fn(nat)->nat,
    u:spec_fn(nat)->real,v:spec_fn(nat)->real,l:spec_fn(nat)->real,r:spec_fn(nat)->real)
    requires relative_history_budget(n,m,nominee,u,v,l,r),
    ensures common_total(m,u,v)<=common_total(n,l,r),
{
    let w=|j:nat|shared_mass(u(j),v(j));let one=|_:nat|1real;
    let h=|i:nat|shared_mass(l(i),r(i));
    assert forall|i:nat| i<n implies projected_mass(m,w,nominee,i)<=#[trigger] h(i) && 0real<=one(i) by {
        assert(projected_mass(m,w,nominee,i)<=l(i) && projected_mass(m,w,nominee,i)<=r(i));
    }
    unit_projection(n,m,w,nominee);
    reward_budget(n,m,w,nominee,h,one);
    assert((|i:nat|h(i)*one(i)) =~= h) by {
        assert forall|i:nat| #[trigger] h(i)*one(i)==h(i) by {assert(h(i)*1real==h(i)) by(nonlinear_arith);}
    }
}
}

verus! {
// Wrong nominations in different predicted-history bins are disjoint.
// Their masses can be charged once per arm over the entire histogram.
pub open spec fn prediction_floors(n:nat,p:spec_fn(nat)->real,l:spec_fn(nat)->real,
    wrong:spec_fn(nat)->real)->bool decreases n {
    n==0 || {
        let i=(n-1) as nat;
        &&& prediction_floors(i,p,l,wrong)
        &&& 0real<=wrong(i) && l(i)<=p(i)+wrong(i)
    }
}
pub open spec fn corrected_prediction(l:spec_fn(nat)->real,cap:real)->spec_fn(nat)->real {
    |i:nat| if l(i)>cap {l(i)-cap} else {0real}
}
pub open spec fn capped_predictions(n:nat,p:spec_fn(nat)->real,l:spec_fn(nat)->real,
    wrong:spec_fn(nat)->real,cap:real)->bool {
    prediction_floors(n,p,l,wrong) && sum(n,wrong)<=cap
}
pub proof fn directly_observed_predictions(n:nat,p:spec_fn(nat)->real,l:spec_fn(nat)->real)
    requires forall|i:nat| i<n ==> l(i)<=#[trigger] p(i),
    ensures capped_predictions(n,p,l,|_:nat|0real,0real),
        sum(n,|_:nat|0real)==0real, decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        directly_observed_predictions(i,p,l);
        assert(l(i)<=p(i));
    }
}
pub proof fn corrected_rows(n:nat,p:spec_fn(nat)->real,l:spec_fn(nat)->real,
    wrong:spec_fn(nat)->real,cap:real)
    requires prediction_floors(n,p,l,wrong),sum(n,wrong)<=cap,
        forall|i:nat| i<n ==> 0real<=#[trigger] p(i),
    ensures 0real<=sum(n,wrong),forall|i:nat| i<n ==> corrected_prediction(l,cap)(i)<=#[trigger] p(i),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        corrected_rows(i,p,l,wrong,cap);
        assert(wrong(i)<=cap);
        assert(corrected_prediction(l,cap)(i)<=p(i));
    }
}
pub proof fn prediction_overlap(n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    l:spec_fn(nat)->real,r:spec_fn(nat)->real,x:spec_fn(nat)->real,y:spec_fn(nat)->real)
    requires prediction_floors(n,p,l,x),prediction_floors(n,q,r,y),
    ensures common_total(n,l,r)-sum(n,x)-sum(n,y)<=common_total(n,p,q), decreases n,
{
    if n>0 {
        let i=(n-1) as nat;prediction_overlap(i,p,q,l,r,x,y);
        assert(shared_mass(l(i),r(i))-x(i)-y(i)<=shared_mass(p(i),q(i)));
    }
}
}

verus! {
pub open spec fn incorrect_bins(m:nat,w:spec_fn(nat)->real,pred:spec_fn(nat)->nat,actual:spec_fn(nat)->nat)
    ->spec_fn(nat)->real {
    |i:nat|event_mass(m,w,|j:nat|pred(j)==i && actual(j)!=i)
}
pub open spec fn projected_bins(m:nat,w:spec_fn(nat)->real,index:spec_fn(nat)->nat)->spec_fn(nat)->real {
    |i:nat|projected_mass(m,w,index,i)
}
pub open spec fn wrong_predictions(n:nat,m:nat,w:spec_fn(nat)->real,
    pred:spec_fn(nat)->nat,actual:spec_fn(nat)->nat)->real {
    event_mass(m,w,|j:nat|pred(j)<n && pred(j)!=actual(j))
}
proof fn wrong_bin(i:nat,m:nat,w:spec_fn(nat)->real,pred:spec_fn(nat)->nat,actual:spec_fn(nat)->nat)
    requires forall|j:nat| j<m ==> 0real<=#[trigger] w(j),
    ensures ({
        let mass=incorrect_bins(m,w,pred,actual)(i);
        &&& mass>=0real
        &&& projected_mass(m,w,pred,i)<=projected_mass(m,w,actual,i)+mass
        &&& wrong_predictions(i+1,m,w,pred,actual)==wrong_predictions(i,m,w,pred,actual)+mass
    }), decreases m,
{
    if m>0 {let j=(m-1) as nat;wrong_bin(i,j,w,pred,actual);assert(0real<=w(j));}
}
pub proof fn prediction_certificate(n:nat,m:nat,w:spec_fn(nat)->real,
    pred:spec_fn(nat)->nat,actual:spec_fn(nat)->nat,lower:spec_fn(nat)->real)
    requires forall|j:nat| j<m ==> 0real<=#[trigger] w(j),
        forall|i:nat| i<n ==> lower(i)<=#[trigger] projected_mass(m,w,pred,i),
    ensures ({
        let wrong=incorrect_bins(m,w,pred,actual);
        &&& prediction_floors(n,projected_bins(m,w,actual),lower,wrong)
        &&& sum(n,wrong)==wrong_predictions(n,m,w,pred,actual)
    }), decreases n,
{
    if n>0 {
        let i=(n-1) as nat;prediction_certificate(i,m,w,pred,actual,lower);
        wrong_bin(i,m,w,pred,actual);assert(lower(i)<=projected_mass(m,w,pred,i));
        let wrong=incorrect_bins(m,w,pred,actual);
        assert(sum(n,wrong)==sum(i,wrong)+wrong(i));
        assert(lower(i)<=projected_bins(m,w,actual)(i)+wrong(i));
    } else {
        no_wrong_predictions(m,w,pred,actual);
    }
}
proof fn no_wrong_predictions(m:nat,w:spec_fn(nat)->real,pred:spec_fn(nat)->nat,actual:spec_fn(nat)->nat)
    ensures wrong_predictions(0,m,w,pred,actual)==0real,decreases m,
{ if m>0 {no_wrong_predictions((m-1) as nat,w,pred,actual);} }
}

verus! {
// Consecutive labels in a row are complete histories with one public prefix.
// Keep the conditional continuation laws attached to that row.
pub struct PrefixContinuation {
    pub count:nat, pub left_mass:real, pub right_mass:real, pub overlap:real,
    pub left:spec_fn(nat)->real, pub right:spec_fn(nat)->real,
}
pub open spec fn prefix_credit(rows:Seq<PrefixContinuation>)->(nat,real) decreases rows.len() {
    if rows.len()==0 {(0nat,0real)} else {
        let (start,credit)=prefix_credit(rows.drop_last());let row=rows.last();
        (start+row.count,credit+shared_mass(row.left_mass,row.right_mass)*row.overlap)
    }
}
pub open spec fn prefix_components(rows:Seq<PrefixContinuation>,p:spec_fn(nat)->real,q:spec_fn(nat)->real)->bool
    decreases rows.len() {
    rows.len()==0 || {
        let prior=rows.drop_last();let start=prefix_credit(prior).0;let row=rows.last();
        &&& prefix_components(prior,p,q)
        &&& 0real<=row.overlap<=common_total(row.count,row.left,row.right)
        &&& group_components(row.count,|i:nat|p(start+i),|i:nat|q(start+i),
            row.left_mass,row.right_mass,row.left,row.right)
    }
}
proof fn shifted_common(start:nat,k:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real)
    ensures common_total(start+k,p,q)==common_total(start,p,q)+common_total(k,|i:nat|p(start+i),|i:nat|q(start+i)),
    decreases k,
{ if k>0 {shifted_common(start,(k-1) as nat,p,q);} }
pub proof fn prefix_continuation_overlap(rows:Seq<PrefixContinuation>,p:spec_fn(nat)->real,q:spec_fn(nat)->real)
    requires prefix_components(rows,p,q),
    ensures prefix_credit(rows).1<=common_total(prefix_credit(rows).0,p,q), decreases rows.len(),
{
    if rows.len()>0 {
        let prior=rows.drop_last();let start=prefix_credit(prior).0;let row=rows.last();
        prefix_continuation_overlap(prior,p,q);
        component_overlap(row.count,|i:nat|p(start+i),|i:nat|q(start+i),row.left_mass,row.right_mass,row.left,row.right);
        shifted_common(start,row.count,p,q);
        let scale=shared_mass(row.left_mass,row.right_mass);
        let overlap=common_total(row.count,row.left,row.right);
        assert(scale*row.overlap<=scale*overlap) by(nonlinear_arith) requires scale>=0real,row.overlap<=overlap;
    }
}
}

verus! {
// Two distinct full terminal labels, ordered as attributed 00, 01. The
// totals are lower bounds. The interval bounds the signed 01 mass difference.
pub struct ReceiverPair {pub left:real,pub right:real,pub low:real,pub high:real}
pub open spec fn receiver_credit(b:ReceiverPair)->real {
    positive_part(shared_mass(shared_mass(b.left,b.right),shared_mass(b.left-b.high,b.right+b.low)))
}
pub proof fn receiver_pair_overlap(b:ReceiverPair,p0:real,p1:real,q0:real,q1:real)
    requires 0real<=p0,0real<=p1,0real<=q0,0real<=q1,
        b.left<=p0+p1,b.right<=q0+q1,b.low<=p1-q1<=b.high,
    ensures receiver_credit(b)<=shared_mass(p0,q0)+shared_mass(p1,q1),
{}

// Splitting one full history on its byte costs overlap only when the two
// outcomes have strictly opposite signed excesses. Exact zeros are free.
pub proof fn receiver_split_loss(p0:real,p1:real,q0:real,q1:real)
    ensures ({
        let total=shared_mass(p0+p1,q0+q1);
        let split=shared_mass(p0,q0)+shared_mass(p1,q1);
        let d=p1-q1;let t=p0+p1-q0-q1;
        &&& total-split==increase(shared_mass(0real,t),d)+increase(d,-shared_mass(0real,-t))
        &&& (split==total)==((p0<=q0 && p1<=q1) || (q0<=p0 && q1<=p1))
    }),
{}

// Exact illustrative probabilities for one pair, leaving uncredited
// histories unrestricted. Neither arm's absolute positive rate is given.
pub proof fn receiver_pair_example(p0:real,p1:real,q0:real,q1:real)
    requires p0>=0real,p1>=0real,q0>=0real,q1>=0real,
        98real/100real<=p0+p1,98real/100real<=q0+q1,
        -1real/100real<=p1-q1<=1real/100real,
    ensures 1real-shared_mass(p0,q0)-shared_mass(p1,q1)<=3real/100real,
{
    receiver_pair_overlap(ReceiverPair{left:98real/100real,right:98real/100real,
        low:-1real/100real,high:1real/100real},p0,p1,q0,q1);
}

// For exact totals and feasible endpoints, one endpoint attains the bound.
pub proof fn receiver_pair_sharp(b:ReceiverPair)->(positive:(real,real))
    requires b.left>=0real,b.right>=0real,-b.right<=b.low<=b.high<=b.left,
    ensures 0real<=positive.0<=b.left,0real<=positive.1<=b.right,b.low<=positive.0-positive.1<=b.high,
        shared_mass(b.left-positive.0,b.right-positive.1)+shared_mass(positive.0,positive.1)==receiver_credit(b),
{
    let d=if b.left-b.high<=b.right+b.low {b.high} else {b.low};
    (positive_part(d),positive_part(-d))
}

pub open spec fn receiver_pairs(n:nat,rows:spec_fn(nat)->ReceiverPair,
    p:spec_fn(nat)->real,q:spec_fn(nat)->real)->bool {
    forall|i:nat| i<n ==> ({
        let b=#[trigger] rows(i);
        &&& b.left<=p(2*i)+p(2*i+1)
        &&& b.right<=q(2*i)+q(2*i+1)
        &&& b.low<=p(2*i+1)-q(2*i+1)<=b.high
    })
}
pub proof fn receiver_pair_budget(n:nat,rows:spec_fn(nat)->ReceiverPair,p:spec_fn(nat)->real,q:spec_fn(nat)->real)
    requires receiver_pairs(n,rows,p,q),
        forall|i:nat| i<2*n ==> 0real<=#[trigger] p(i) && 0real<=q(i),
    ensures sum(n,|i:nat| receiver_credit(rows(i)))<=common_total(2*n,p,q),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        receiver_pair_budget(i,rows,p,q);
        receiver_pair_overlap(rows(i),p(2*i),p(2*i+1),q(2*i),q(2*i+1));
        let f=|j:nat|shared_mass(p(j),q(j));
        assert(sum(2*n,f)==sum(2*i+1,f)+f(2*i+1));
        assert(sum(2*i+1,f)==sum(2*i,f)+f(2*i));
    }
}
}

verus! {
// The first k pairs differ in the qualified byte. Later labels (including
// failures and stops) keep their entire original histories.
pub open spec fn receiver_merged(k:nat,p:spec_fn(nat)->real)->spec_fn(nat)->real {
    |i:nat| if i<k {p(2*i)+p(2*i+1)} else {p(i+k)}
}
pub open spec fn receiver_errors(k:nat,p:spec_fn(nat)->real,guess:spec_fn(nat)->bool)->real {
    sum(k,|i:nat| if guess(i) {p(2*i)} else {p(2*i+1)})
}
pub open spec fn receiver_loss(k:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real)->real {
    sum(k,|i:nat| {
        let d=p(2*i+1)-q(2*i+1);
        let t=p(2*i)+p(2*i+1)-q(2*i)-q(2*i+1);
        increase(shared_mass(0real,t),d)+increase(d,-shared_mass(0real,-t))
    })
}

proof fn receiver_prefix_loss(k:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,guess:spec_fn(nat)->bool)
    requires forall|i:nat| i<2*k ==> 0real<=#[trigger] p(i) && 0real<=q(i),
    ensures ({
        let merged=sum(k,|i:nat|shared_mass(p(2*i)+p(2*i+1),q(2*i)+q(2*i+1)));
        &&& merged==common_total(2*k,p,q)+receiver_loss(k,p,q)
        &&& 0real<=receiver_loss(k,p,q)<=receiver_errors(k,p,guess)+receiver_errors(k,q,guess)
    }),
    decreases k,
{
    if k>0 {
        let i=(k-1) as nat;
        receiver_prefix_loss(i,p,q,guess);
        receiver_split_loss(p(2*i),p(2*i+1),q(2*i),q(2*i+1));
        let f=|j:nat|shared_mass(p(j),q(j));
        assert(sum(2*k,f)==sum(2*i+1,f)+f(2*i+1));
        assert(sum(2*i+1,f)==sum(2*i,f)+f(2*i));
        assert(p(2*i)>=0real && p(2*i+1)>=0real);
    }
}

pub proof fn receiver_aggregate(n:nat,k:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,guess:spec_fn(nat)->bool)
    requires 2*k<=n,forall|i:nat| i<n ==> 0real<=#[trigger] p(i) && 0real<=q(i),
    ensures ({
        let merged=common_total((n-k) as nat,receiver_merged(k,p),receiver_merged(k,q));
        &&& merged==common_total(n,p,q)+receiver_loss(k,p,q)
        &&& 0real<=receiver_loss(k,p,q)<=receiver_errors(k,p,guess)+receiver_errors(k,q,guess)
    }),
    decreases n,
{
    if n>2*k {receiver_aggregate((n-1) as nat,k,p,q,guess);}
    else {
        receiver_prefix_loss(k,p,q,guess);
        finite_terms(k,|i:nat|shared_mass(receiver_merged(k,p)(i),receiver_merged(k,q)(i)),
            |i:nat|shared_mass(p(2*i)+p(2*i+1),q(2*i)+q(2*i+1)));
    }
}

// Two equiprobable times, with opposite byte assignments. Both marginal
// distributions agree even though the complete histories are disjoint.
pub proof fn receiver_marginals_witness()
    ensures ({
        let p=|i:nat| if i==0 || i==3 {1real/2real} else {0real};
        let q=|i:nat| if i==1 || i==2 {1real/2real} else {0real};
        &&& common_total(2,receiver_merged(2,p),receiver_merged(2,q))==1real
        &&& p(1)+p(3)==q(1)+q(3)
        &&& common_total(4,p,q)==0real
    }),
{reveal_with_fuel(sum,5);}
}

verus! {
pub proof fn zero_column(n:nat,w:spec_fn(nat)->real,x:spec_fn(nat)->real)
    requires forall|i:nat| i<n && #[trigger] w(i)!=0real ==> x(i)==0real,
    ensures avg(n,w,x)==0real,
    decreases n,
{if n>0 {let i=(n-1) as nat;zero_column(i,w,x);assert(w(i)*x(i)==0real);}}
}

verus! {
pub proof fn zero_sum(n:nat,f:spec_fn(nat)->real)
    requires forall|i:nat| i<n ==> #[trigger] f(i)==0real,
    ensures sum(n,f)==0real,decreases n,
{if n>0 {zero_sum((n-1) as nat,f);}}
}

verus! {
// Distinct complete transcript bins in one batch, normalized by each
// arm's full planned size. Missing records earn no common mass.
pub proof fn batch_test_loss(n:nat,l:spec_fn(nat)->real,r:spec_fn(nat)->real,test:spec_fn(nat)->bool)
    ensures common_total(n,l,r)<=event_mass(n,l,|i:nat|!test(i))+event_mass(n,r,test),
    decreases n
{
    if n>0 {batch_test_loss((n-1) as nat,l,r,test);}
}

proof fn batch_average(n:nat,w:spec_fn(nat)->real,x:spec_fn(nat)->real,score:spec_fn(nat)->real,
    capital:real,t:real)
    requires forall|j:nat| j<n ==> 0real<=#[trigger] w(j) &&
        (w(j)>0real ==> x(j)*(1real+t)<=capital*(1real+score(j))),
    ensures avg(n,w,x)*(1real+t)<=capital*(sum(n,w)+avg(n,w,score)),
    decreases n
{
    if n>0 {
        let j=(n-1) as nat;
        batch_average(j,w,x,score,capital,t);
        assert(avg(n,w,x)==avg(j,w,x)+w(j)*x(j));
        assert(avg(n,w,score)==avg(j,w,score)+w(j)*score(j));
        assert(sum(n,w)==sum(j,w)+w(j));
        assert(w(j)*x(j)*(1real+t)<=capital*(w(j)+w(j)*score(j))) by(nonlinear_arith)
            requires w(j)>=0real,w(j)>0real ==> x(j)*(1real+t)<=capital*(1real+score(j));
        assert((avg(j,w,x)+w(j)*x(j))*(1real+t)<=
            capital*(sum(j,w)+w(j)+avg(j,w,score)+w(j)*score(j))) by(nonlinear_arith)
            requires avg(j,w,x)*(1real+t)<=capital*(sum(j,w)+avg(j,w,score)),
                w(j)*x(j)*(1real+t)<=capital*(w(j)+w(j)*score(j));
        assert(avg(n,w,x)*(1real+t)<=capital*(sum(n,w)+avg(n,w,score))) by(nonlinear_arith)
            requires avg(n,w,x)==avg(j,w,x)+w(j)*x(j),avg(n,w,score)==avg(j,w,score)+w(j)*score(j),
                sum(n,w)==sum(j,w)+w(j),
                (avg(j,w,x)+w(j)*x(j))*(1real+t)<=capital*(sum(j,w)+w(j)+avg(j,w,score)+w(j)*score(j));
    } else {
        assert(avg(n,w,x)==0real && avg(n,w,score)==0real && sum(n,w)==0real);
    }
}

pub open spec fn conditional_batch_law(t:Tree<real>,node:Node,n:nat,ceiling:spec_fn(Node)->real)->bool decreases n {
    let m=(t.arity)(node);let w=|j:nat|(t.mass)(node,j);let score=|j:nat|(t.coin)(node,j);
    n==0 || (0real<=ceiling(node)<=1real && sum(m,w)==1real && avg(m,w,score)<=ceiling(node) &&
        forall|j:nat| j<m ==> 0real<=#[trigger] w(j) && (w(j)>0real ==>
            0real<=score(j)<=1real && conditional_batch_law(t,node.push(j),(n-1) as nat,ceiling)))
}
pub open spec fn conditional_batch_crossing(t:Tree<real>,n:nat,ceiling:spec_fn(Node)->real)->spec_fn(Node,real)->real decreases n {
    if n==0 {|_:Node,c:real|if c>=1real {1real} else {0real}} else {
        let next=conditional_batch_crossing(t,(n-1) as nat,ceiling);
        |node:Node,c:real|if c>=1real {1real} else {
            avg((t.arity)(node),|j:nat|(t.mass)(node,j),|j:nat|next(node.push(j),
                c*(1real+(t.coin)(node,j))/(1real+ceiling(node))))
        }
    }
}
#[verifier::auto_ext_equal(assert, ensures)]
pub proof fn conditional_batch_confidence(t:Tree<real>,node:Node,n:nat,ceiling:spec_fn(Node)->real,capital:real)
    requires conditional_batch_law(t,node,n,ceiling),0real<=capital,
    ensures conditional_batch_crossing(t,n,ceiling)(node,capital)<=capital,
    decreases n
{
    reveal_with_fuel(conditional_batch_crossing,2);
    if n>0 && capital<1real {
        let upper=ceiling(node);
        let k=(n-1) as nat;let m=(t.arity)(node);
        let w=|j:nat|(t.mass)(node,j);let score=|j:nat|(t.coin)(node,j);
        let next=conditional_batch_crossing(t,k,ceiling);
        let x=|j:nat|next(node.push(j),capital*(1real+score(j))/(1real+upper));
        assert forall|j:nat| j<m implies 0real<=#[trigger] w(j) &&
            (w(j)>0real ==> x(j)*(1real+upper)<=capital*(1real+score(j))) by {
            if w(j)>0real {
                let c=capital*(1real+score(j))/(1real+upper);
                assert(c>=0real && c*(1real+upper)==capital*(1real+score(j))) by(nonlinear_arith)
                    requires capital>=0real,score(j)>=0real,upper>=0real,c==capital*(1real+score(j))/(1real+upper);
                conditional_batch_confidence(t,node.push(j),k,ceiling,c);
                assert(x(j)*(1real+upper)<=capital*(1real+score(j))) by(nonlinear_arith)
                    requires x(j)<=c,upper>=0real,c*(1real+upper)==capital*(1real+score(j));
            }
        }
        assert(x =~= (|j:nat|next(node.push(j),capital*(1real+(t.coin)(node,j))/(1real+upper))));
        assert(conditional_batch_crossing(t,n,ceiling)(node,capital)==avg(m,w,x));
        batch_average(m,w,x,score,capital,upper);
        assert(avg(m,w,x)<=capital) by(nonlinear_arith)
            requires avg(m,w,x)*(1real+upper)<=capital*(1real+avg(m,w,score)),
                avg(m,w,score)<=upper,upper>=0real,capital>=0real;
    }
}

pub open spec fn batch_law(t:Tree<real>,node:Node,n:nat,upper:real)->bool {
    conditional_batch_law(t,node,n,|_:Node|upper)
}
pub open spec fn batch_crossing(t:Tree<real>,n:nat,upper:real)->spec_fn(Node,real)->real {
    conditional_batch_crossing(t,n,|_:Node|upper)
}
pub proof fn batch_confidence(t:Tree<real>,node:Node,n:nat,upper:real,capital:real)
    requires batch_law(t,node,n,upper),0real<=upper<=1real,0real<=capital,
    ensures batch_crossing(t,n,upper)(node,capital)<=capital,
{
    conditional_batch_confidence(t,node,n,|_:Node|upper,capital);
}
}

verus! {
// l and r include the true decisions of every slot. Their conditional
// expectations are the original arm rates for this reader and final test.
pub proof fn batch_expected_loss(n:nat,w:spec_fn(nat)->real,l:spec_fn(nat)->real,
    r:spec_fn(nat)->real,credit:spec_fn(nat)->real)
    requires forall|j:nat| j<n ==> 0real<=#[trigger] w(j) &&
        (w(j)>0real ==> l(j)+credit(j)<=1real+r(j)),
    ensures avg(n,w,l)+avg(n,w,credit)<=sum(n,w)+avg(n,w,r),
    decreases n
{
    if n>0 {
        let j=(n-1) as nat;
        batch_expected_loss(j,w,l,r,credit);
        assert(w(j)*l(j)+w(j)*credit(j)<=w(j)+w(j)*r(j)) by(nonlinear_arith)
            requires w(j)>=0real,w(j)>0real ==> l(j)+credit(j)<=1real+r(j);
    }
}
}

verus! {
// Convert certified histogram rows and conditional marginal acceptance rates
// directly into the score ceiling used by batch_confidence.
pub proof fn batch_marginal_bound(m:nat,w:spec_fn(nat)->real,bins:spec_fn(nat)->nat,
    left:spec_fn(nat)->spec_fn(nat)->real,right:spec_fn(nat)->spec_fn(nat)->real,
    pick:spec_fn(nat)->spec_fn(nat)->bool,la:spec_fn(nat)->real,ra:spec_fn(nat)->real)
    requires sum(m,w)==1real,
        forall|j:nat| j<m ==> 0real<=#[trigger] w(j) && (w(j)>0real ==> {
            let k=bins(j);let l=left(j);let r=right(j);let f=pick(j);
            &&& event_mass(k,l,f)<=la(j) && event_mass(k,l,|i:nat|!f(i))<=1real-la(j)
            &&& event_mass(k,r,f)<=ra(j) && event_mass(k,r,|i:nat|!f(i))<=1real-ra(j)
        }),
    ensures ({
        let c=|j:nat|common_total(bins(j),left(j),right(j));
        let gap=avg(m,w,la)-avg(m,w,ra);
        &&& gap<=1real-avg(m,w,c)
        &&& -gap<=1real-avg(m,w,c)
    }),
{
    let c=|j:nat|common_total(bins(j),left(j),right(j));
    assert forall|j:nat| j<m implies 0real<=#[trigger] w(j) && (w(j)>0real ==>
        la(j)+c(j)<=1real+ra(j) && ra(j)+c(j)<=1real+la(j)) by {
        let k=bins(j);let l=left(j);let r=right(j);let f=pick(j);let no=|i:nat|!f(i);
        batch_test_loss(k,l,r,f);
        batch_test_loss(k,l,r,no);
        assert((|i:nat|!no(i)) =~= f);
    }
    batch_expected_loss(m,w,la,ra,c);
    batch_expected_loss(m,w,ra,la,c);
}
}

verus! {
pub open spec fn batch_product(n:nat,f:spec_fn(nat)->real)->real decreases n {
    if n==0 {1real} else {batch_product((n-1) as nat,f)*f((n-1) as nat)}
}
pub open spec fn power(x:real,n:nat)->real decreases n {
    if n==0 {1real} else {power(x,(n-1) as nat)*x}
}
proof fn power_positive(x:real,n:nat)
    requires x>=0real, ensures power(x,n)>=0real, decreases n
{
    if n>0 {
        power_positive(x,(n-1) as nat);
        assert(power(x,(n-1) as nat)*x>=0real) by(nonlinear_arith)
            requires power(x,(n-1) as nat)>=0real,x>=0real;
    }
}

// Tangent inequality for x^(k+1) at b.
proof fn tangent(x:real,b:real,k:nat)
    requires x>=0real,b>=0real,
    ensures power(x,k+1)>=power(b,k)*(b+((k+1) as real)*(x-b)),
    decreases k
{
    if k>0 {
        let j=(k-1) as nat;tangent(x,b,j);power_positive(b,j);
        assert(j+1==k);
        assert(power(x,k)*x>=power(b,j)*b*(b+((k as real)+1real)*(x-b))) by(nonlinear_arith)
            requires power(x,k)>=power(b,j)*(b+(k as real)*(x-b)),
                x>=0real,b>=0real,power(b,j)>=0real,(k as real)>=0real;
        assert(power(x,k+1)==power(x,k)*x);
        assert(power(b,k)==power(b,j)*b);
        assert(power(x,k+1)>=power(b,k)*(b+((k+1) as real)*(x-b))) by(nonlinear_arith)
            requires power(x,k+1)==power(x,k)*x,power(b,k)==power(b,j)*b,
                ((k+1) as real)==(k as real)+1real,
                power(x,k)*x>=power(b,j)*b*(b+((k as real)+1real)*(x-b));
    } else {
        reveal_with_fuel(power,2);
        assert(power(x,k+1)==x && power(b,k)==1real);
    }
}

proof fn sum_nonnegative_batch(n:nat,f:spec_fn(nat)->real)
    requires forall|i:nat| i<n ==> #[trigger] f(i)>=0real,
    ensures sum(n,f)>=0real, decreases n
{if n>0 {sum_nonnegative_batch((n-1) as nat,f);}}

pub proof fn batch_geometric_bound(n:nat,f:spec_fn(nat)->real,bound:real)
    requires bound>=0real, sum(n,f)<=(n as real)*bound,
        forall|i:nat| i<n ==> #[trigger] f(i)>=0real,
    ensures batch_product(n,f)<=power(bound,n),
    decreases n
{
    if n>1 {
        let k=(n-1) as nat;let b=sum(k,f)/(k as real);
        sum_nonnegative_batch(k,f);
        assert(b>=0real && (k as real)*b==sum(k,f)) by(nonlinear_arith)
            requires (k as real)>0real,sum(k,f)>=0real,b==sum(k,f)/(k as real);
        batch_geometric_bound(k,f,b);tangent(bound,b,k);power_positive(b,k);
        assert(f(k)<=b+((k+1) as real)*(bound-b)) by(nonlinear_arith)
            requires (k as real)*b==sum(k,f),sum(k,f)+f(k)<=((k as real)+1real)*bound;
        assert(batch_product(k,f)*f(k)<=power(bound,k+1)) by(nonlinear_arith)
            requires batch_product(k,f)<=power(b,k),f(k)>=0real,power(b,k)>=0real,
                f(k)<=b+((k+1) as real)*(bound-b),
                power(bound,k+1)>=power(b,k)*(b+((k+1) as real)*(bound-b));
    } else {
        reveal_with_fuel(batch_product,2);reveal_with_fuel(power,2);reveal_with_fuel(sum,2);
    }
}
}

verus! {
proof fn summed_gap(n:nat,u:spec_fn(nat)->real,g:spec_fn(nat)->real)
    requires forall|i:nat| i<n ==> #[trigger] u(i)+g(i)<=1real,
    ensures sum(n,|i:nat|1real+u(i))+sum(n,g)<=2real*(n as real),
    decreases n
{if n>0 {summed_gap((n-1) as nat,u,g);}}

// u is the conditional mean batch credit. g is the oriented conditional
// acceptance gap. The transfer premise concerns the whole planned run.
pub proof fn campaign_denominator(n:nat,u:spec_fn(nat)->real,g:spec_fn(nat)->real,
    deployed_gap:real,slack:real)
    requires n>0,0real<=deployed_gap<=1real,0real<=slack<=1real,
        forall|i:nat| i<n ==> 0real<=#[trigger] u(i) && u(i)+g(i)<=1real,
        (n as real)*(deployed_gap-slack)<=sum(n,g),
    ensures batch_product(n,|i:nat|1real+u(i))<=power(2real-deployed_gap+slack,n),
{
    summed_gap(n,u,g);
    let bound=2real-deployed_gap+slack;let f=|i:nat|1real+u(i);
    assert(sum(n,f)<=(n as real)*bound) by(nonlinear_arith)
        requires sum(n,f)+sum(n,g)<=2real*(n as real),
            (n as real)*(deployed_gap-slack)<=sum(n,g),bound==2real-deployed_gap+slack;
    batch_geometric_bound(n,f,bound);
}
}

verus! {
// Positive weight shifts bound any test with stratum rates in [0,1].
proof fn weight_shift(n:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,f:spec_fn(nat)->real)
    requires forall|i:nat| i<n ==> 0real<=#[trigger] f(i)<=1real,
    ensures avg(n,p,f)-avg(n,q,f)<=excess(n,p,q),
    decreases n
{
    if n>0 {
        let i=(n-1) as nat;weight_shift(i,p,q,f);
        assert(p(i)*f(i)-q(i)*f(i)<=if p(i)>q(i) {p(i)-q(i)} else {0real}) by(nonlinear_arith)
            requires 0real<=f(i)<=1real;
    }
}
pub proof fn stratified_transfer(n:nat,dl:spec_fn(nat)->real,cl:spec_fn(nat)->real,
    dr:spec_fn(nat)->real,cr:spec_fn(nat)->real,l:spec_fn(nat)->real,r:spec_fn(nat)->real)
    requires forall|i:nat| i<n ==> 0real<=#[trigger] l(i)<=1real,
        forall|i:nat| i<n ==> 0real<=#[trigger] r(i)<=1real,
    ensures avg(n,dl,l)-avg(n,dr,r) <= avg(n,cl,l)-avg(n,cr,r)+excess(n,dl,cl)+excess(n,cr,dr),
{
    weight_shift(n,dl,cl,l);weight_shift(n,cr,dr,r);
}
}

verus! {
// Follow the particular action chosen by a reader at each full prefix.
// Cost counts real rejections plus ideal acceptances on the retained
// captures at that prefix. The two orientations use complementary tests.
pub open spec fn reader_tree_law(node:Node,n:nat,stop:spec_fn(Node)->bool,
    replies:spec_fn(Node)->nat,credit:spec_fn(Node)->real,cost:spec_fn(Node)->real)->bool decreases n
{
    if n==0 || stop(node) {credit(node)<=cost(node)} else {
        let m=replies(node);
        &&& credit(node)<=sum(m,|i:nat|credit(node.push(i)))
        &&& sum(m,|i:nat|cost(node.push(i)))<=cost(node)
        &&& forall|i:nat| i<m ==> reader_tree_law(#[trigger] node.push(i),(n-1) as nat,stop,replies,credit,cost)
    }
}
pub proof fn reader_tree_loss(node:Node,n:nat,stop:spec_fn(Node)->bool,
    replies:spec_fn(Node)->nat,credit:spec_fn(Node)->real,cost:spec_fn(Node)->real)
    requires reader_tree_law(node,n,stop,replies,credit,cost),
    ensures credit(node)<=cost(node),
    decreases n
{
    reveal_with_fuel(reader_tree_law,2);
    if n>0 && !stop(node) {
        let m=replies(node);
        let x=|i:nat|credit(node.push(i));let y=|i:nat|cost(node.push(i));
        assert forall|i:nat| i<m implies #[trigger] x(i)<=y(i) by {
            reader_tree_loss(node.push(i),(n-1) as nat,stop,replies,credit,cost);
        }
        sum_order(m,x,y);
    }
}
}

verus! {
// Evaluate an assignment conditional on the latent target decisions of all
// slots. Only the marginal inclusion probability of each slot is needed.
pub type Assignment=spec_fn(nat,nat)->bool;
pub open spec fn slot_row(selected:Assignment,draw:nat,size:nat)->spec_fn(nat)->real {
    |slot:nat|if selected(draw,slot) {1real/(size as real)} else {0real}
}
pub open spec fn inclusion(m:nat,w:spec_fn(nat)->real,selected:Assignment,slot:nat)->real {
    event_mass(m,w,|j:nat|selected(j,slot))
}
proof fn inclusion_weight(m:nat,w:spec_fn(nat)->real,selected:Assignment,slot:nat,size:nat)
    requires size>0,
    ensures avg(m,w,|j:nat|slot_row(selected,j,size)(slot))*(size as real)
        ==event_mass(m,w,|j:nat|selected(j,slot)),
    decreases m
{
    if m>0 {
        let j=(m-1) as nat;inclusion_weight(j,w,selected,slot,size);
        let old=avg(j,w,|a:nat|slot_row(selected,a,size)(slot));
        let add=slot_row(selected,j,size)(slot);
        assert((old+w(j)*add)*(size as real)==old*(size as real)+(if selected(j,slot) {w(j)} else {0real}))
            by(nonlinear_arith) requires (size as real)>0real,
                add==(if selected(j,slot) {1real/(size as real)} else {0real});
    }
}
pub proof fn assigned_first_probe(n:nat,size:nat,m:nat,w:spec_fn(nat)->real,selected:Assignment,
    accepts:spec_fn(nat)->bool)
    requires 0<size<=n,
        forall|i:nat| i<n ==> #[trigger] inclusion(m,w,selected,i)==(size as real)/(n as real),
    ensures avg(m,w,|j:nat|event_mass(n,slot_row(selected,j,size),accepts))
        ==event_mass(n,|_:nat|1real/(n as real),accepts),
{
    let root=Seq::<nat>::empty();
    let all=|_:nat|1real/(n as real);
    let rows:TerminalRows=|node:Node| if node.len()==0 {all} else {slot_row(selected,node.last(),size)};
    assert forall|i:nat| i<n implies #[trigger] (rows(root))(i)==avg(m,w,|j:nat|(rows(root.push(j)))(i)) by {
        inclusion_weight(m,w,selected,i,size);
        assert(inclusion(m,w,selected,i)==(size as real)/(n as real));
        let a=avg(m,w,|j:nat|slot_row(selected,j,size)(i));
        assert(a==1real/(n as real)) by(nonlinear_arith)
            requires a*(size as real)==(size as real)/(n as real),(size as real)>0real,(n as real)>0real;
        assert((|j:nat|(rows(root.push(j)))(i)) =~= (|j:nat|slot_row(selected,j,size)(i)));
    }
    branch_event(n,m,w,rows,root,accepts);
    assert((|j:nat|event_mass(n,rows(root.push(j)),accepts)) =~=
           (|j:nat|event_mass(n,slot_row(selected,j,size),accepts)));
}
}

verus! {
// A selected slot contributes at most its full-population target mass
// in expectation. No lower bound on its inclusion probability is needed.
pub open spec fn cap_weight(n:nat,upper:real)->real {
    if upper<=0real {0real} else {1real/((n as real)*upper)}
}
proof fn selected_weight(m:nat,w:spec_fn(nat)->real,selected:Assignment,i:nat,value:real)
    ensures avg(m,w,|j:nat|if selected(j,i) {value} else {0real})
        ==inclusion(m,w,selected,i)*value,
    decreases m
{
    if m>0 {
        let j=(m-1) as nat;selected_weight(j,w,selected,i,value);
        let pre=inclusion(j,w,selected,i);
        assert(inclusion(m,w,selected,i)==pre+(if selected(j,i) {w(j)} else {0real}));
        assert((pre+(if selected(j,i) {w(j)} else {0real}))*value==
            pre*value+w(j)*(if selected(j,i) {value} else {0real})) by(nonlinear_arith);
    }
}
pub open spec fn capped_row(n:nat,selected:Assignment,upper:spec_fn(nat)->real,j:nat)->spec_fn(nat)->real {
    |i:nat|if selected(j,i) {cap_weight(n,upper(i))} else {0real}
}
#[verifier::auto_ext_equal(assert, ensures)]
pub proof fn capped_assignment(n:nat,m:nat,w:spec_fn(nat)->real,selected:Assignment,
    upper:spec_fn(nat)->real,accepts:spec_fn(nat)->bool)
    requires n>0,forall|i:nat| i<n ==> 0real<=#[trigger] inclusion(m,w,selected,i)<=upper(i)<=1real,
    ensures ({
        let selected_row=|j:nat|capped_row(n,selected,upper,j);
        avg(m,w,|j:nat|event_mass(n,selected_row(j),accepts))<=event_mass(n,|_:nat|1real/(n as real),accepts)
    }),
{
    let root=Seq::<nat>::empty();
    let mean=|i:nat|inclusion(m,w,selected,i)*cap_weight(n,upper(i));
    let selected_row=|j:nat|capped_row(n,selected,upper,j);
    let rows:TerminalRows=|p:Node| if p.len()==0 {mean} else {selected_row(p.last())};
    assert forall|i:nat| i<n implies #[trigger] (rows(root))(i)==avg(m,w,|j:nat|(rows(root.push(j)))(i)) by {
        selected_weight(m,w,selected,i,cap_weight(n,upper(i)));
        assert((|j:nat|(rows(root.push(j)))(i)) =~=
            (|j:nat|if selected(j,i) {cap_weight(n,upper(i))} else {0real}));
    }
    branch_event(n,m,w,rows,root,accepts);
    assert((|j:nat|event_mass(n,rows(root.push(j)),accepts)) =~=
        (|j:nat|event_mass(n,selected_row(j),accepts)));
    let f=|i:nat|if accepts(i) {mean(i)} else {0real};
    let all=|_:nat|1real/(n as real);
    let g=|i:nat|if accepts(i) {all(i)} else {0real};
    assert forall|i:nat| i<n implies #[trigger] f(i)<=g(i) by {
        let p=inclusion(m,w,selected,i);let u=upper(i);
        assert(0real<=p<=u<=1real);
        if accepts(i) && u>0real {
            assert(p<=u);
            assert(p*(1real/((n as real)*u))<=1real/(n as real)) by(nonlinear_arith)
                requires (n as real)>0real,u>0real,p<=u;
        } else if accepts(i) {
            assert(f(i)==0real);
            assert(0real<=1real/(n as real)) by(nonlinear_arith) requires (n as real)>0real;
        }
    }
    sum_order(n,f,g);
    assert(avg(m,w,|j:nat|event_mass(n,selected_row(j),accepts))==event_mass(n,mean,accepts));
    assert(event_mass(n,mean,accepts)==sum(n,f));
    assert(event_mass(n,all,accepts)==sum(n,g));
}

pub proof fn weighted_batch_ceiling(m:nat,w:spec_fn(nat)->real,credit:spec_fn(nat)->real,
    reject_left:spec_fn(nat)->real,accept_right:spec_fn(nat)->real,l:real,r:real)
    requires forall|j:nat| j<m ==> 0real<=#[trigger] w(j) &&
        (w(j)>0real ==> credit(j)<=reject_left(j)+accept_right(j)),
        avg(m,w,reject_left)<=1real-l,avg(m,w,accept_right)<=r,
    ensures avg(m,w,credit)<=1real-(l-r),
{
    weighted_batch_add(m,w,credit,reject_left,accept_right);
}
proof fn weighted_batch_add(m:nat,w:spec_fn(nat)->real,c:spec_fn(nat)->real,
    a:spec_fn(nat)->real,b:spec_fn(nat)->real)
    requires forall|j:nat| j<m ==> 0real<=#[trigger] w(j) && (w(j)>0real ==> c(j)<=a(j)+b(j)),
    ensures avg(m,w,c)<=avg(m,w,a)+avg(m,w,b),decreases m
{
    if m>0 {
        let j=(m-1) as nat;weighted_batch_add(j,w,c,a,b);
        assert(w(j)*c(j)<=w(j)*a(j)+w(j)*b(j)) by(nonlinear_arith)
            requires w(j)>=0real,w(j)>0real ==> c(j)<=a(j)+b(j);
    }
}
}

verus! {
// Reach includes the assigned root group (if any). At step k+1 the
// logger must also have executed the target's next probe on the same path.
pub type PrefixReach=spec_fn(nat,nat,nat)->bool;
pub open spec fn reach_probability(m:nat,w:spec_fn(nat)->real,reach:PrefixReach,i:nat,k:nat)->real {
    event_mass(m,w,|j:nat|reach(j,i,k))
}
pub open spec fn prefix_inclusion_bound(base:real,step:spec_fn(nat)->real,joint:spec_fn(nat)->real,k:nat)->real
    decreases k
{
    if k==0 {base} else {
        let d=(k-1) as nat;
        let continued=prefix_inclusion_bound(base,step,joint,d)*step(d);
        if continued<=joint(d) {continued} else {joint(d)}
    }
}
pub proof fn prefix_reach_bound(k:nat,prob:spec_fn(nat)->real,base:real,step:spec_fn(nat)->real,
    joint:spec_fn(nat)->real)
    requires 0real<=prob(0)<=base<=1real,
        forall|d:nat| d<k ==> 0real<=#[trigger] prob(d+1)<=prob(d)*step(d)
            && 0real<=step(d)<=1real && prob(d+1)<=joint(d),
    ensures 0real<=prob(k)<=prefix_inclusion_bound(base,step,joint,k)<=1real,
    decreases k
{
    if k>0 {
        let d=(k-1) as nat;prefix_reach_bound(d,prob,base,step,joint);
        let prev=prefix_inclusion_bound(base,step,joint,d);
        assert(d+1==k);
        assert(0real<=prob(k)<=prev*step(d)<=1real) by(nonlinear_arith)
            requires 0real<=prob(k)<=prob(d)*step(d),0real<=step(d)<=1real,
                0real<=prob(d)<=prev<=1real;
    }
}
pub open spec fn stopped_selection(reach:PrefixReach,depth:spec_fn(nat)->nat)->Assignment {
    |j:nat,i:nat|reach(j,i,depth(i))
}
pub open spec fn stopped_upper(base:spec_fn(nat)->real,step:spec_fn(nat)->spec_fn(nat)->real,
    joint:spec_fn(nat)->spec_fn(nat)->real,depth:spec_fn(nat)->nat)->spec_fn(nat)->real {
    |i:nat|prefix_inclusion_bound(base(i),step(i),joint(i),depth(i))
}
#[verifier::auto_ext_equal(assert, ensures)]
pub proof fn stopped_prefix_assignment(n:nat,m:nat,w:spec_fn(nat)->real,reach:PrefixReach,
    depth:spec_fn(nat)->nat,base:spec_fn(nat)->real,step:spec_fn(nat)->spec_fn(nat)->real,
    joint:spec_fn(nat)->spec_fn(nat)->real,accepts:spec_fn(nat)->bool)
    requires n>0,forall|i:nat| i<n ==> 0real<=#[trigger] reach_probability(m,w,reach,i,0)<=base(i)<=1real,
        forall|i:nat,d:nat| i<n && d<depth(i) ==> {
            let p=#[trigger] reach_probability(m,w,reach,i,d+1);
            &&& 0real<=p<=reach_probability(m,w,reach,i,d)*step(i)(d)
            &&& 0real<=step(i)(d)<=1real
            &&& p<=joint(i)(d)
        },
    ensures ({
        let selected=stopped_selection(reach,depth);
        let upper=stopped_upper(base,step,joint,depth);
        avg(m,w,|j:nat|event_mass(n,capped_row(n,selected,upper,j),accepts))
            <=event_mass(n,|_:nat|1real/(n as real),accepts)
    }),
{
    let selected=stopped_selection(reach,depth);
    let upper=stopped_upper(base,step,joint,depth);
    assert forall|i:nat| i<n implies 0real<=#[trigger] inclusion(m,w,selected,i)<=upper(i)<=1real by {
        let p=|d:nat|reach_probability(m,w,reach,i,d);
        assert forall|d:nat| d<depth(i) implies 0real<=#[trigger] p(d+1)<=p(d)*step(i)(d) && 0real<=step(i)(d)<=1real && p(d+1)<=joint(i)(d) by {
            assert(0real<=reach_probability(m,w,reach,i,d+1)<=p(d)*step(i)(d));
        }
        assert(0real<=reach_probability(m,w,reach,i,0)<=base(i)<=1real);
        prefix_reach_bound(depth(i),p,base(i),step(i),joint(i));
        assert((|j:nat|selected(j,i)) =~= (|j:nat|reach(j,i,depth(i))));
    }
    capped_assignment(n,m,w,selected,upper,accepts);
    let row=|j:nat|capped_row(n,selected,upper,j);
    assert((|j:nat|event_mass(n,row(j),accepts)) =~=
        (|j:nat|event_mass(n,capped_row(n,selected,upper,j),accepts)));
}
}

verus! {
// Terminal weights depend on the depth of the target's stop. Continuing
// can increase the total weight, so sum costs only at that target's leaves.
pub open spec fn stopped_cost(n:nat,stop:spec_fn(Node)->bool,replies:spec_fn(Node)->nat,
    at_stop:spec_fn(Node)->real)->spec_fn(Node)->real decreases n
{
    if n==0 {at_stop} else {
        let next=stopped_cost((n-1) as nat,stop,replies,at_stop);
        |h:Node|if stop(h) {at_stop(h)} else {sum(replies(h),|i:nat|next(h.push(i)))}
    }
}
pub open spec fn prefix_credit_law(h:Node,n:nat,stop:spec_fn(Node)->bool,replies:spec_fn(Node)->nat,
    credit:spec_fn(Node)->real,at_stop:spec_fn(Node)->real)->bool decreases n
{
    if n==0 || stop(h) {credit(h)<=at_stop(h)} else {
        &&& credit(h)<=sum(replies(h),|i:nat|credit(h.push(i)))
        &&& forall|i:nat| i<replies(h) ==> prefix_credit_law(#[trigger] h.push(i),(n-1) as nat,
            stop,replies,credit,at_stop)
    }
}
pub proof fn stopped_prefix_credit(h:Node,n:nat,stop:spec_fn(Node)->bool,replies:spec_fn(Node)->nat,
    credit:spec_fn(Node)->real,at_stop:spec_fn(Node)->real)
    requires prefix_credit_law(h,n,stop,replies,credit,at_stop),
    ensures credit(h)<=stopped_cost(n,stop,replies,at_stop)(h),
    decreases n
{
    reveal_with_fuel(prefix_credit_law,2);
    if n>0 && !stop(h) {
        let k=(n-1) as nat;let next=stopped_cost(k,stop,replies,at_stop);
        let x=|i:nat|credit(h.push(i));let y=|i:nat|next(h.push(i));
        assert forall|i:nat| i<replies(h) implies #[trigger] x(i)<=y(i) by {
            stopped_prefix_credit(h.push(i),k,stop,replies,credit,at_stop);
        }
        sum_order(replies(h),x,y);
    }
}
}

verus! {
// Evaluate the accepting bit only when the environment has actually stopped.
// A run that continues forever contributes no finite acceptance witness.
pub open spec fn at_stop<P,U,A>(g:Game<P,U,A>)->Game<P,U,A> {
    Game{env:g.env,host:g.host,test:|h:j::History<P>|(g.env)(h).is_none() && (g.test)(h)}
}

#[verifier::auto_ext_equal(assert, ensures)]
pub proof fn stopped_increases<S,C,P,U,A>(world:j::World<S,C,P,U,A>,g:Game<P,U,A>,t:Tree<C>,
    s:S,h:j::History<P>,p:Node,d:nat)
    requires reached_law(world,at_stop(g),t,s,h,p,d+1),
    ensures rate(world,at_stop(g),t,s,h,p,d)<=rate(world,at_stop(g),t,s,h,p,d+1),
    decreases d,
{
    let game=at_stop(g);
    reveal_with_fuel(rates,2);
    if (t.arity)(p)>0 && (g.env)(h).is_some() {
        if d==0 { reached_unit(world,game,t,s,h,p,1); }
        else {
            let n=(t.arity)(p);let w=|k:nat|(t.mass)(p,k);
            let x=children(world,game,t,rates(world,game,t,(d-1) as nat),s,h,p);
            let y=children(world,game,t,rates(world,game,t,d),s,h,p);
            assert forall|k:nat| k<n implies #[trigger] w(k)*x(k)<=w(k)*y(k) by {
                if w(k)>0real {
                    let out=j::advance(world,g.host,s,h,(g.env)(h).unwrap(),(t.coin)(p,k));
                    stopped_increases(world,g,t,out.0,h.push(out.1),p.push(k),(d-1) as nat);
                    assert(x(k)<=y(k));
                }
                assert(w(k)*x(k)<=w(k)*y(k)) by(nonlinear_arith)
                    requires w(k)>=0real, w(k)>0real ==> x(k)<=y(k);
            }
            sum_order(n,|k:nat|w(k)*x(k),|k:nat|w(k)*y(k));
        }
    }
}

pub open spec fn upper_bound(f:spec_fn(nat)->real,p:real)->bool {
    forall|d:nat| #[trigger] f(d)<=p
}
pub open spec fn supremum(f:spec_fn(nat)->real,p:real)->bool {
    upper_bound(f,p) && forall|q:real| #[trigger] upper_bound(f,q) ==> p<=q
}

// The two suprema need not be attained, or approached at the same depth.
pub proof fn supremum_gap(x:spec_fn(nat)->real,y:spec_fn(nat)->real,p:real,q:real,e:real)
    requires supremum(x,p),supremum(y,q),
        forall|d:nat| -e<=#[trigger] x(d)-y(d)<=e,
    ensures -e<=p-q<=e,
{
    assert(upper_bound(x,q+e));
    assert forall|d:nat| #[trigger] y(d)<=p+e by {
        assert(x(d)<=p);
        assert(-e<=x(d)-y(d));
    }
    assert(upper_bound(y,p+e));
}
}
