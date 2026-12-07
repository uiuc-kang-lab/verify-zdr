//! Integrate adaptive wire reductions over common, unrevealed setup and scheduling coins.
use super::*;
use super::reconstruction as rec;
use super::super::measured::bootstrap as boot;
use vstd::prelude::*;
verus! {

// A prefix-only vote may stop before input. A continuing observer receives the
// sampled public prefix and thereafter only the ordinary joint histories.
#[verifier::reject_recursive_types(G)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(A)]
pub enum Observer<G,U,A> {
    Stop(bool), Continue(j::Env<Wire<G>,U>,j::Host<Wire<G>,A>,j::Test<Wire<G>>),
}
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(G)]
pub struct Conditional<S,C,T,K,U,A,L,G> {
    pub real:j::World<S,C,rec::Released<G>,U,A>,pub ideal:j::World<T,K,rec::Released<G>,U,A>,
    pub real_cost:rec::Actual<S,U,A,C>,pub ideal_cost:rec::Actual<T,U,A,K>,
    pub real_law:prob::Law<(S,Seq<C>)>,pub ideal_law:prob::Law<(T,Seq<K>)>,
    pub step:Step<L,A,G>,pub local:L,pub wire_error:nat,pub units:nat,
}
pub struct Votes {pub mass:nat,pub real:nat,pub ideal:nat,pub wire:nat,pub real_bad:nat,pub ideal_bad:nat}

// Name the first bad *reached* round; a failure after a stop incurs no loss.
pub open spec fn first<S,C,U,A,L,G>(w:j::World<S,C,rec::Released<G>,U,A>,inc:rec::Actual<S,U,A,C>,
    step:Step<L,A,G>,env:j::Env<Wire<G>,U>,host:j::Host<Wire<G>,A>,s:S,l:Ledger<L>,
    h:j::History<Wire<G>>,t:Seq<C>)->Option<nat>
    decreases t.len(),
{
    if t.len()==0 || env(h).is_none() {None} else {
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);let p=w(s,cmd.0,a,t[0]).1;
        if inc(s,cmd.0,a,t[0])!=step(l.local,a,rec::bare(p)).1 {Some(0)} else {
            let next=j::advance(metered(rec::protocol(w),step),host,(s,l),h,cmd,t[0]);
            match first(w,inc,step,env,host,next.0.0,next.0.1,h.push(next.1),t.skip(1)) {
                None=>None,Some(i)=>Some(1+i),
            }
        }
    }
}
pub proof fn first_loss<S,C,U,A,L,G>(w:j::World<S,C,rec::Released<G>,U,A>,inc:rec::Actual<S,U,A,C>,
    step:Step<L,A,G>,env:j::Env<Wire<G>,U>,host:j::Host<Wire<G>,A>,s:S,l:Ledger<L>,
    h:j::History<Wire<G>>,t:Seq<C>)
    ensures ({
        let at=first(w,inc,step,env,host,s,l,h,t);
        &&& at.is_none()==rec::reached(w,inc,step,env,host,s,l,h,t)
        &&& at.is_some() ==> at.unwrap()<t.len()
    }),
    decreases t.len(),
{
    if t.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();let next=j::advance(metered(rec::protocol(w),step),host,(s,l),h,cmd,t[0]);
        first_loss(w,inc,step,env,host,next.0.0,next.0.1,h.push(next.1),t.skip(1));
    }
}

pub open spec fn bad_mass<S,C,U,A,L,G>(w:j::World<S,C,rec::Released<G>,U,A>,inc:rec::Actual<S,U,A,C>,
    step:Step<L,A,G>,env:j::Env<Wire<G>,U>,host:j::Host<Wire<G>,A>,l:Ledger<L>,law:prob::Law<(S,Seq<C>)>)->nat {
    prob::expectation(law,|z:(S,Seq<C>)| if first(w,inc,step,env,host,z.0,l,seq![],z.1).is_some() {1} else {0})
}
proof fn bad_votes<S,C,U,A,L,G>(w:j::World<S,C,rec::Released<G>,U,A>,inc:rec::Actual<S,U,A,C>,
    step:Step<L,A,G>,env:j::Env<Wire<G>,U>,host:j::Host<Wire<G>,A>,test:j::Test<Wire<G>>,
    l:Ledger<L>,law:prob::Law<(S,Seq<C>)>)
    ensures bad_mass(w,inc,step,env,host,l,law)==rec::totals(w,inc,step,env,host,test,l,law).2,
{
    let before=|z:(S,Seq<C>)| if first(w,inc,step,env,host,z.0,l,seq![],z.1).is_some() {1nat} else {0};
    let score=|z:(S,Seq<C>)|rec::score(w,inc,step,env,host,test,l,z);
    let after=|z:(S,Seq<C>)|score(z).2;
    assert forall|z:(S,Seq<C>)| #[trigger] before(z)==after(z) by {
        first_loss(w,inc,step,env,host,z.0,l,seq![],z.1);
    }
    prob::agree(law,before,after);
}
pub open spec fn valid<S,C,T,K,U,A,L,G>(b:Conditional<S,C,T,K,U,A,L,G>,who:Observer<G,U,A>,
    opening:nat,denom:nat)->bool {
    match who {
        Observer::Stop(_)=>true,
        Observer::Continue(env,host,test)=>{
            let l=Ledger{local:b.local,work:opening};
            let r=rec::totals(b.real,b.real_cost,b.step,env,host,test,l,b.real_law);
            let i=rec::totals(b.ideal,b.ideal_cost,b.step,env,host,test,l,b.ideal_law);
            let m=prob::weight(b.real_law);let n=prob::weight(b.ideal_law);
            &&& m>0 && n>0 && b.units*(m*n)==denom
            &&& r.1*n<=i.1*m+b.wire_error && i.1*m<=r.1*n+b.wire_error
        },
    }
}
pub open spec fn votes<S,C,T,K,U,A,L,G>(b:Conditional<S,C,T,K,U,A,L,G>,who:Observer<G,U,A>,opening:nat,
    denom:nat)->Votes {
    match who {
        Observer::Stop(yes)=>{let n=if yes {denom} else {0nat};
            Votes{mass:denom,real:n,ideal:n,wire:0,real_bad:0,ideal_bad:0}},
        Observer::Continue(env,host,test)=>{
            let l=Ledger{local:b.local,work:opening};
            let r=rec::totals(b.real,b.real_cost,b.step,env,host,test,l,b.real_law);
            let i=rec::totals(b.ideal,b.ideal_cost,b.step,env,host,test,l,b.ideal_law);
            let m=prob::weight(b.real_law);let n=prob::weight(b.ideal_law);let k=b.units;
            Votes{mass:k*(m*n),real:k*(r.0*n),ideal:k*(i.0*m),wire:k*b.wire_error,
                real_bad:k*(bad_mass(b.real,b.real_cost,b.step,env,host,l,b.real_law)*n),
                ideal_bad:k*(bad_mass(b.ideal,b.ideal_cost,b.step,env,host,l,b.ideal_law)*m)}
        },
    }
}
pub open spec fn bounded(v:Votes)->bool {
    let loss=v.wire+v.real_bad+v.ideal_bad;
    v.real<=v.ideal+loss && v.ideal<=v.real+loss
}
proof fn scale(x:nat,y:nat,e:nat,a:nat,b:nat,k:nat)
    requires x<=y+e+a+b,
    ensures k*x<=k*y+k*e+k*a+k*b,
{assert(k*x<=k*y+k*e+k*a+k*b) by(nonlinear_arith) requires x<=y+e+a+b;}
proof fn conditional<S,C,T,K,U,A,L,G>(b:Conditional<S,C,T,K,U,A,L,G>,who:Observer<G,U,A>,
    opening:nat,denom:nat)
    requires valid(b,who,opening,denom),
    ensures bounded(votes(b,who,opening,denom)),votes(b,who,opening,denom).mass==denom,
{
    if let Observer::Continue(env,host,test)=who {
        let l=Ledger{local:b.local,work:opening};
        bad_votes(b.real,b.real_cost,b.step,env,host,test,l,b.real_law);
        bad_votes(b.ideal,b.ideal_cost,b.step,env,host,test,l,b.ideal_law);
        rec::compare(b.real,b.ideal,b.real_cost,b.ideal_cost,b.step,env,host,test,l,b.real_law,b.ideal_law,b.wire_error);
        let r=rec::totals(b.real,b.real_cost,b.step,env,host,test,l,b.real_law);
        let i=rec::totals(b.ideal,b.ideal_cost,b.step,env,host,test,l,b.ideal_law);
        let m=prob::weight(b.real_law);let n=prob::weight(b.ideal_law);
        scale(r.0*n,i.0*m,b.wire_error,r.2*n,i.2*m,b.units);
        scale(i.0*m,r.0*n,b.wire_error,r.2*n,i.2*m,b.units);
    }
}
pub open spec fn mixed<X>(law:prob::Law<X>,f:spec_fn(X)->Votes)->Votes {
    Votes{mass:prob::expectation(law,|s|f(s).mass),real:prob::expectation(law,|s|f(s).real),ideal:prob::expectation(law,|s|f(s).ideal),
        wire:prob::expectation(law,|s|f(s).wire),real_bad:prob::expectation(law,|s|f(s).real_bad),
        ideal_bad:prob::expectation(law,|s|f(s).ideal_bad)}
}
pub(super) proof fn integrate<X>(law:prob::Law<X>,f:spec_fn(X)->Votes)
    requires forall|j:int| 0<=j<law.len() ==> bounded(f((#[trigger] law[j]).0)),
    ensures bounded(mixed(law,f)),
    decreases law.len(),
{
    if law.len()>0 {
        let pre=law.drop_last();
        assert forall|j:int| 0<=j<pre.len() implies bounded(f((#[trigger] pre[j]).0)) by {assert(pre[j]==law[j]);}
        integrate(pre,f);
        assert(law.last()==law[law.len()-1]);
        let v=f(law.last().0);let k=law.last().1;
        scale(v.real,v.ideal,v.wire,v.real_bad,v.ideal_bad,k);
        scale(v.ideal,v.real,v.wire,v.real_bad,v.ideal_bad,k);
    }
}

pub(super) proof fn same_mass<X>(law:prob::Law<X>,f:spec_fn(X)->Votes,denom:nat)
    requires forall|i:int| 0<=i<law.len() ==> f((#[trigger] law[i]).0).mass==denom,
    ensures mixed(law,f).mass==prob::weight(law)*denom,
    decreases law.len(),
{
    if law.len()>0 {
        let pre=law.drop_last();let k=law.last().1;
        assert(law.last()==law[law.len()-1]);
        assert forall|i:int| 0<=i<pre.len() implies f((#[trigger] pre[i]).0).mass==denom by {assert(pre[i]==law[i]);}
        same_mass(pre,f,denom);
        assert((prob::weight(pre)+k)*denom==prob::weight(pre)*denom+k*denom) by(nonlinear_arith);
    } else {assert(prob::weight(law)*denom==0) by(nonlinear_arith) requires prob::weight(law)==0;}
}
// Normalize the two conditional continuation laws *before* mixing. The seed's
// probability is always its outer weight / weight(seeds), even when different
// seeds have different continuation masses. The physical host, environment and
// test receive only the visible prefix. A conditional wire reduction may fix the
// scheduler seed internally; the required conditional bound can therefore be
// stronger than a bound for the marginal wire distribution.
// Dividing real, ideal and the three losses by the same returned mass gives
// the normalized probability bound for the physical, adaptively stopped game.
pub proof fn hidden_seed<P,B,H,S,C,T,K,U,A,L,G>(seeds:prob::Law<boot::Seed<B,H>>,denom:nat,
    next:boot::Next<P,B>,stop:boot::Stop<P>,observer:spec_fn(boot::Prefix<P>)->Observer<G,U,A>,
    setup:spec_fn(boot::Prefix<P>,H)->Conditional<S,C,T,K,U,A,L,G>)
    requires prob::weight(seeds)>0,denom>0,
        forall|i:int| 0<=i<seeds.len() ==> ({
            let s=(#[trigger] seeds[i]).0;let p=boot::sample(next,stop,boot::empty(),s.tape);
            stop(p) && valid(setup(p,s.leftover),observer(p),p.retired,denom)
        }),
    ensures ({
        let f=|s:boot::Seed<B,H>|{
            let p=boot::sample(next,stop,boot::empty(),s.tape);
            votes(setup(p,s.leftover),observer(p),boot::total(p.rows),denom)
        };
        let v=mixed(seeds,f);
        &&& bounded(v) && v.mass==prob::weight(seeds)*denom
        &&& v.wire+v.real_bad+v.ideal_bad==0 ==> v.real==v.ideal
    }),
{
    let f=|s:boot::Seed<B,H>|{
        let p=boot::sample(next,stop,boot::empty(),s.tape);
        votes(setup(p,s.leftover),observer(p),boot::total(p.rows),denom)
    };
    assert forall|i:int| 0<=i<seeds.len() implies bounded(f((#[trigger] seeds[i]).0)) && f(seeds[i].0).mass==denom by {
        let s=seeds[i].0;let p=boot::sample(next,stop,boot::empty(),s.tape);
        boot::prefix_counter(next,stop,boot::empty(),s.tape);
        conditional(setup(p,s.leftover),observer(p),p.retired,denom);
    }
    integrate(seeds,f);
    same_mass(seeds,f,denom);

}
}
