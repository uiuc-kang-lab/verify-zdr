//! Evaluate a named full transcript against the ideal tape marginal alone.
use crate::{read_slack_forecast as s,read_progress_forecast as r,read_ticket_mass as tally,
    progress_forecast as t,isolated_counts as count,isolated_stream as st,joint as j};
use vstd::prelude::*;

verus! {
pub type Path<A,O>=t::History<r::Key<A,O>,nat>;
pub open spec fn scan<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,fs:F,ms:N,h:j::History<r::Row<O>>,
    tail:j::History<r::Row<O>>,low:nat,coins:Seq<(K,V)>)->Option<Path<A,O>> decreases tail.len(),
{
    let cmd=env(h);
    if cmd.is_none() || coins.len()==0 {if tail.len()==0 {Some(seq![])} else {None}}
    else if tail.len()==0 {None}
    else {
        let (u,signal)=cmd.unwrap();let a=host(j::host_history(h),signal);
        let (z,residual,private)=j::ideal(p,fun,b)((fs,ms),u,a,coins[0]);
        let row=tail.first();
        if row.signal!=signal || row.public.1!=residual || row.private!=private {None}
        else {
            let next=low+row.public.0;
            match scan(p,fun,b,env,host,z.0,z.1,h.push(row),tail.drop_first(),next,coins.skip(1)) {
                Some(v)=>Some(seq![((a,residual),next)]+v),None=>None,
            }
        }
    }
}
proof fn replay<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,fs:F,ms:N,h:j::History<r::Row<O>>,
    tail:j::History<r::Row<O>>,low:nat,deck:s::Deck,coins:Seq<(K,V)>)
    ensures ({
        let sim=j::ideal(s::propose(p),fun,s::publish(b));
        (j::run(sim,env,host,(fs,(ms,deck)),h,coins)==h+tail)==
            match scan(p,fun,b,env,host,fs,ms,h,tail,low,coins) {
                None=>false,Some(v)=>s::follows(deck,v,low)
            }
    }),decreases tail.len(),
{
    let sim=j::ideal(s::propose(p),fun,s::publish(b));let state=(fs,(ms,deck));let end=j::run(sim,env,host,state,h,coins);
    if coins.len()==0 || env(h).is_none() {if tail.len()==0 {assert(h+tail =~= h);}}
    else {
        let cmd=env(h).unwrap();let (next,row)=j::advance(sim,host,state,h,cmd,coins[0]);
        j::retains(sim,env,host,next,h.push(row),coins.skip(1));
        assert(h.push(row).is_prefix_of(end));assert(h.push(row)[h.len() as int]==row);
        assert(end[h.len() as int]==row);
        if tail.len()>0 {
            let want=tail.first();let a=host(j::host_history(h),cmd.1);
            assert((h+tail)[h.len() as int]==want);
            let z=j::ideal(p,fun,b)((fs,ms),cmd.0,a,coins[0]);
            if want.signal==cmd.1 && want.public.1==z.1 && want.private==z.2 {
                let key=(a,z.1);let (newdeck,got)=s::draw(deck,s::width(key));let n=low+want.public.0;
                let rest=scan(p,fun,b,env,host,z.0.0,z.0.1,h.push(want),tail.drop_first(),n,coins.skip(1));
                if let Some(v)=rest {
                    let path=seq![(key,n)]+v;
                    assert(path.first()==(key,n));assert(path.drop_first() =~= v);
                }
                if want.public.0==got {
                    assert(want==row);assert(h.push(row)+tail.drop_first() =~= h+tail);
                    replay(p,fun,b,env,host,z.0.0,z.0.1,h.push(row),tail.drop_first(),n,newdeck,coins.skip(1));
                }
            }
        }
    }
}
pub struct Tape<F,N,K,V> {pub weight:nat,pub fs:F,pub ms:N,pub coins:Seq<(K,V)>}
pub open spec fn atom<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,x:Tape<F,N,K,V>,h:j::History<r::Row<O>>,slack:nat)->nat {
    match scan(p,fun,b,env,host,x.fs,x.ms,seq![],h,0,x.coins) {None=>0,Some(v)=>tally::mass(v,0,16,slack)}
}
pub open spec fn runs<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,x:Tape<F,N,K,V>,slack:nat)
    ->spec_fn(nat)->j::History<r::Row<O>> {
    |i:nat|j::run(j::ideal(s::propose(p),fun,s::publish(b)),env,host,(x.fs,(x.ms,s::initial(slack,i))),seq![],x.coins)
}
pub proof fn atom_law<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,x:Tape<F,N,K,V>,h:j::History<r::Row<O>>,slack:nat)
    ensures t::votes(|k:nat|runs(p,fun,b,env,host,x,slack)(k)==h,t::ways(16,slack))==atom(p,fun,b,env,host,x,h,slack),
{
    let f=|k:nat|runs(p,fun,b,env,host,x,slack)(k)==h;let n=t::ways(16,slack);
    let scanned=scan(p,fun,b,env,host,x.fs,x.ms,seq![],h,0,x.coins);
    assert(Seq::empty()+h =~= h);
    assert forall|k:nat| k<n implies #[trigger] f(k)==(match scanned {
        Some(v)=>s::follows(s::initial(slack,k),v,0),None=>false
    }) by {replay(p,fun,b,env,host,x.fs,x.ms,seq![],h,0,s::initial(slack,k),x.coins);}
    if let Some(v)=scanned {
        let g=|i:nat|s::follows(s::Deck{yes:16,no:slack,ticket:i},v,0);
        tally::equal_votes(f,g,n);tally::exact(v,0,16,slack);
    } else {tally::constant(f,n,false);}
}
pub open spec fn weighted_atoms<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,xs:Seq<Tape<F,N,K,V>>,h:j::History<r::Row<O>>,slack:nat)
    ->nat decreases xs.len(),
{
    if xs.len()==0 {0} else {weighted_atoms(p,fun,b,env,host,xs.drop_last(),h,slack)+
        xs.last().weight*atom(p,fun,b,env,host,xs.last(),h,slack)}
}
pub struct Batch<H> {pub weight:nat,pub run:spec_fn(nat)->H}
pub open spec fn select<H>(x:Batch<H>,test:spec_fn(H)->bool)->spec_fn(nat)->bool {
    |i:nat|test((x.run)(i))
}
pub open spec fn law<H>(xs:Seq<Batch<H>>,n:nat,test:spec_fn(H)->bool)->nat decreases xs.len() {
    if xs.len()==0 {0} else {
        let x=xs.last();
        law(xs.drop_last(),n,test)+x.weight*t::votes(select(x,test),n)
    }
}
pub open spec fn batches<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,xs:Seq<Tape<F,N,K,V>>,slack:nat)
    ->Seq<Batch<j::History<r::Row<O>>>> {
    xs.map(|_,x:Tape<F,N,K,V>|Batch{weight:x.weight,run:runs(p,fun,b,env,host,x,slack)})
}
pub proof fn marginal<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,xs:Seq<Tape<F,N,K,V>>,h:j::History<r::Row<O>>,slack:nat)
    ensures weighted_atoms(p,fun,b,env,host,xs,h,slack)==law(batches(p,fun,b,env,host,xs,slack),t::ways(16,slack),|v|v==h),
    decreases xs.len(),
{
    if xs.len()>0 {
        let bs=batches(p,fun,b,env,host,xs,slack);let x=xs.last();
        assert(bs.drop_last() =~= batches(p,fun,b,env,host,xs.drop_last(),slack));
        assert(bs.last()==bs[xs.len()-1]);assert(x==xs[xs.len()-1]);
        assert(select(bs.last(),|v|v==h) =~= (|k:nat|runs(p,fun,b,env,host,x,slack)(k)==h));
        atom_law(p,fun,b,env,host,x,h,slack);marginal(p,fun,b,env,host,xs.drop_last(),h,slack);
    }
}

// Singletons split any acceptance event into disjoint parts. The rest
// of the ideal support never needs to be materialized by the evaluator.
proof fn singleton_votes<H>(run:spec_fn(nat)->H,n:nat,test:spec_fn(H)->bool,h:H)
    ensures t::votes(|i:nat|test(run(i)),n)==t::votes(|i:nat|test(run(i)) && run(i)!=h,n)+
        if test(h) {t::votes(|i:nat|run(i)==h,n)} else {0nat},
    decreases n,
{if n>0 {singleton_votes(run,(n-1) as nat,test,h);}}
proof fn singleton<H>(xs:Seq<Batch<H>>,n:nat,test:spec_fn(H)->bool,h:H)
    ensures law(xs,n,test)==law(xs,n,|v:H|test(v) && v!=h)+if test(h) {law(xs,n,|v:H|v==h)} else {0nat},
    decreases xs.len(),
{
    if xs.len()>0 {
        let x=xs.last();singleton(xs.drop_last(),n,test,h);singleton_votes(x.run,n,test,h);
        let f=|i:nat|test((x.run)(i));let a=|i:nat|test((x.run)(i)) && (x.run)(i)!=h;let b=|i:nat|(x.run)(i)==h;
        assert(select(x,test) =~= f);
        assert(select(x,|v:H|test(v) && v!=h) =~= a);
        assert(select(x,|v:H|v==h) =~= b);
        if test(h) {assert(x.weight*t::votes(f,n)==x.weight*t::votes(a,n)+x.weight*t::votes(b,n)) by(nonlinear_arith)
            requires t::votes(f,n)==t::votes(a,n)+t::votes(b,n);}
    }
}
pub open spec fn named<H>(labels:Seq<H>,q:spec_fn(H)->nat,f:spec_fn(H)->bool)->nat decreases labels.len() {
    if labels.len()==0 {0} else {let h=labels.last();named(labels.drop_last(),q,f)+if f(h) {q(h)} else {0nat}}
}
proof fn named_equal<H>(labels:Seq<H>,q:spec_fn(H)->nat,f:spec_fn(H)->bool,g:spec_fn(H)->bool)
    requires forall|i:int| 0<=i<labels.len() ==> f(#[trigger] labels[i])==g(labels[i]),
    ensures named(labels,q,f)==named(labels,q,g),
    decreases labels.len(),
{
    if labels.len()>0 {
        let p=labels.drop_last();assert forall|i:int| 0<=i<p.len() implies #[trigger] p[i]==labels[i] by {};
        assert(labels.last()==labels[labels.len()-1]);named_equal(p,q,f,g);
    }
}
proof fn outside_zero<H>(xs:Seq<Batch<H>>,n:nat,test:spec_fn(H)->bool)
    requires forall|h:H| !#[trigger] test(h),
    ensures law(xs,n,test)==0,
    decreases xs.len(),
{if xs.len()>0 {let x=xs.last();tally::constant(select(x,test),n,false);outside_zero(xs.drop_last(),n,test);}}

pub proof fn named_event<H>(labels:Seq<H>,xs:Seq<Batch<H>>,n:nat,f:spec_fn(H)->bool)
    requires labels.no_duplicates(),
    ensures ({
        let q=|h:H|law(xs,n,|v:H|v==h);
        &&& named(labels,q,f)<=law(xs,n,f)
        &&& (forall|h:H| #[trigger] f(h) ==> labels.contains(h)) ==> named(labels,q,f)==law(xs,n,f)
    }),
    decreases labels.len(),
{
    if labels.len()>0 {
        let p=labels.drop_last();let h=labels.last();let g=|v:H|f(v) && v!=h;
        let q=|h:H|law(xs,n,|v:H|v==h);
        assert(labels =~= p.push(h));assert(!p.contains(h));
        assert forall|i:int| 0<=i<p.len() implies f(#[trigger] p[i])==g(p[i]) by {};
        named_equal(p,q,f,g);named_event(p,xs,n,g);singleton(xs,n,f,h);
        if forall|v:H| #[trigger] f(v) ==> labels.contains(v) {
            assert forall|v:H| #[trigger] g(v) implies p.contains(v) by {};
        }
    } else if forall|h:H| #[trigger] f(h) ==> labels.contains(h) {outside_zero(xs,n,f);}
}
pub open spec fn all<H>()->spec_fn(H)->bool {|_:H|true}
proof fn complement_votes<H>(run:spec_fn(nat)->H,n:nat,f:spec_fn(H)->bool)
    ensures t::votes(|i:nat|f(run(i)),n)+t::votes(|i:nat|!f(run(i)),n)==n,
    decreases n,
{if n>0 {complement_votes(run,(n-1) as nat,f);}}
proof fn complement<H>(xs:Seq<Batch<H>>,n:nat,f:spec_fn(H)->bool)
    ensures law(xs,n,f)+law(xs,n,|v:H|!f(v))==law(xs,n,all()),
    decreases xs.len(),
{
    if xs.len()>0 {
        let x=xs.last();let a=|i:nat|f((x.run)(i));let b=|i:nat|!f((x.run)(i));
        assert(select(x,f) =~= a);assert(select(x,|v:H|!f(v)) =~= b);
        assert(select(x,all()) =~= (|i:nat|all()((x.run)(i))));
        complement_votes(x.run,n,f);complement(xs.drop_last(),n,f);tally::constant(|i:nat|all()((x.run)(i)),n,true);
        assert(x.weight*t::votes(a,n)+x.weight*t::votes(b,n)==x.weight*n) by(nonlinear_arith)
            requires t::votes(a,n)+t::votes(b,n)==n;
    }
}
// p and q below are integer masses in common units.
proof fn arithmetic<H>(hs:Seq<H>,p:spec_fn(H)->nat,q:spec_fn(H)->nat,f:spec_fn(H)->bool)
    ensures ({
        let shared=|v:H|count::min(p(v),q(v));let best=|v:H|hs.contains(v) && p(v)>q(v);
        let common=named(hs,shared,all());let total=named(hs,p,all());
        &&& named(hs,p,f)+common<=total+named(hs,q,f)
        &&& named(hs,p,f)+named(hs,p,|v:H|!f(v))==total
        &&& named(hs,p,best)+common==total+named(hs,q,best)
    }),
    decreases hs.len(),
{
    if hs.len()>0 {
        let a=hs.drop_last();let h=hs.last();arithmetic(a,p,q,f);
        let best=|v:H|hs.contains(v) && p(v)>q(v);let prev=|v:H|a.contains(v) && p(v)>q(v);
        assert(hs =~= a.push(h));assert forall|i:int| 0<=i<a.len() implies best(#[trigger] a[i])==prev(a[i]) by {};
        named_equal(a,p,best,prev);named_equal(a,q,best,prev);
    }
}
proof fn scale<H>(hs:Seq<H>,q:spec_fn(H)->nat,d:nat,f:spec_fn(H)->bool)
    ensures named(hs,|h:H|q(h)*d,f)==named(hs,q,f)*d,
    decreases hs.len(),
{
    let scaled=|h:H|q(h)*d;
    if hs.len()>0 {
        let a=hs.drop_last();let h=hs.last();scale(a,q,d,f);
        let u=named(a,q,f);let v=if f(h) {q(h)} else {0nat};
        assert(named(hs,q,f)==u+v);
        assert(named(a,scaled,f)==u*d);
        assert(named(hs,scaled,f)==named(a,scaled,f)+v*d);
        assert((u+v)*d==u*d+v*d) by(nonlinear_arith);
    } else {assert(named(hs,scaled,f)==0 && named(hs,q,f)==0);}
}

pub proof fn exact_gap<H>(hs:Seq<H>,p:spec_fn(H)->nat,xs:Seq<Batch<H>>,n:nat,f:spec_fn(H)->bool)
    requires hs.no_duplicates(),
    ensures ({
        let l=named(hs,p,all());let r=law(xs,n,all());let total=l*r;
        let q=|h:H|law(xs,n,|v:H|v==h);
        let common=named(hs,|h:H|count::min(p(h)*r,q(h)*l),all());
        let best=|h:H|hs.contains(h) && p(h)*r>q(h)*l;
        &&& named(hs,p,f)*r+common<=total+law(xs,n,f)*l
        &&& law(xs,n,f)*l+common<=total+named(hs,p,f)*r
        &&& named(hs,p,best)*r+common==total+law(xs,n,best)*l
    }),
{
    let l=named(hs,p,all());let r=law(xs,n,all());let q=|h:H|law(xs,n,|v:H|v==h);
    let a=|h:H|p(h)*r;let b=|h:H|q(h)*l;let neg=|h:H|!f(h);let best=|h:H|hs.contains(h) && a(h)>b(h);
    arithmetic(hs,a,b,f);arithmetic(hs,a,b,neg);arithmetic(hs,p,q,f);complement(xs,n,f);
    named_event(hs,xs,n,f);named_event(hs,xs,n,neg);named_event(hs,xs,n,best);
    assert forall|v:H| #[trigger] best(v) implies hs.contains(v) by {};
    assert(named(hs,q,best)==law(xs,n,best));
    assert((|v:H|count::min(a(v),b(v))) =~= (|v:H|count::min(p(v)*r,q(v)*l)));
    assert((|v:H|hs.contains(v) && p(v)*r>q(v)*l) =~= best);
    scale(hs,p,r,f);scale(hs,p,r,neg);scale(hs,p,r,all());scale(hs,p,r,best);
    scale(hs,q,l,f);scale(hs,q,l,neg);scale(hs,q,l,best);
    assert(named(hs,q,f)*l<=law(xs,n,f)*l && named(hs,q,neg)*l<=law(xs,n,neg)*l) by(nonlinear_arith)
        requires named(hs,q,f)<=law(xs,n,f),named(hs,q,neg)<=law(xs,n,neg);
    assert(law(xs,n,f)*l+law(xs,n,neg)*l==l*r && named(hs,p,f)*r+named(hs,p,neg)*r==l*r) by(nonlinear_arith)
        requires law(xs,n,f)+law(xs,n,neg)==r,named(hs,p,f)+named(hs,p,neg)==l;
    let c=named(hs,|h:H|count::min(a(h),b(h)),all());
    assert(named(hs,p,f)*r+c<=l*r+named(hs,q,f)*l);
    assert(named(hs,p,neg)*r+c<=l*r+named(hs,q,neg)*l);
    assert(named(hs,p,best)*r+c==l*r+named(hs,q,best)*l);
}
pub open spec fn column<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,xs:Seq<Tape<F,N,K,V>>,slack:nat)
    ->spec_fn(j::History<r::Row<O>>)->nat {
    |h|weighted_atoms(p,fun,b,env,host,xs,h,slack)
}
pub open spec fn intersection<H>(left:spec_fn(H)->nat,right:spec_fn(H)->nat,l:nat,i:nat)->spec_fn(H)->nat {
    |h:H|count::min(left(h)*i,right(h)*l)
}
pub open spec fn common_units<H>(hs:Seq<H>,left:spec_fn(H)->nat,right:spec_fn(H)->nat,l:nat,i:nat)->nat {
    named(hs,intersection(left,right,l,i),all())
}
pub open spec fn optimal_event<H>(hs:Seq<H>,left:spec_fn(H)->nat,right:spec_fn(H)->nat,l:nat,i:nat)->spec_fn(H)->bool {
    |h:H|hs.contains(h) && left(h)*i>right(h)*l
}
// The real law is a table of distinct complete transcripts in its support.
// The ideal law is a separately weighted tape list. Both may use different
// integer denominators. Divide the final counts only when both are positive.
pub proof fn application<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,xs:Seq<Tape<F,N,K,V>>,slack:nat,
    hs:Seq<j::History<r::Row<O>>>,actual:spec_fn(j::History<r::Row<O>>)->nat,test:j::Test<r::Row<O>>)
    requires hs.no_duplicates(),
    ensures ({
        let bs=batches(p,fun,b,env,host,xs,slack);let n=t::ways(16,slack);
        let l=named(hs,actual,all());let i=law(bs,n,all());let total=l*i;
        let q=column(p,fun,b,env,host,xs,slack);
        let common=common_units(hs,actual,q,l,i);
        let best=optimal_event(hs,actual,q,l,i);
        &&& named(hs,actual,test)*i+common<=total+law(bs,n,test)*l
        &&& law(bs,n,test)*l+common<=total+named(hs,actual,test)*i
        &&& named(hs,actual,best)*i+common==total+law(bs,n,best)*l
    }),
{
    let bs=batches(p,fun,b,env,host,xs,slack);let n=t::ways(16,slack);
    let q=column(p,fun,b,env,host,xs,slack);
    assert(q =~= (|h:j::History<r::Row<O>>|law(bs,n,|v|v==h))) by {
        assert forall|h:j::History<r::Row<O>>| #[trigger] q(h)==law(bs,n,|v|v==h) by {
            marginal(p,fun,b,env,host,xs,h,slack);
        }
    }
    exact_gap(hs,actual,bs,n,test);
}

proof fn dominated<H>(hs:Seq<H>,lo:spec_fn(H)->nat,hi:spec_fn(H)->nat,f:spec_fn(H)->bool)
    requires forall|i:int| 0<=i<hs.len() ==> lo(#[trigger] hs[i])<=hi(hs[i]),
    ensures named(hs,lo,f)<=named(hs,hi,f),
    decreases hs.len(),
{
    if hs.len()>0 {
        let p=hs.drop_last();assert forall|i:int| 0<=i<p.len() implies #[trigger] p[i]==hs[i] by {};
        assert(hs.last()==hs[hs.len()-1]);dominated(p,lo,hi,f);
    }
}
proof fn event_credit<H>(hs:Seq<H>,xs:Seq<Batch<H>>,n:nat,d:nat,credit:spec_fn(H)->nat,f:spec_fn(H)->bool)
    requires hs.no_duplicates(),forall|i:int| 0<=i<hs.len() ==>
        credit(#[trigger] hs[i])<=law(xs,n,|v:H|v==hs[i])*d,
    ensures named(hs,credit,f)<=law(xs,n,f)*d,
{
    let q=|h:H|law(xs,n,|v:H|v==h);
    dominated(hs,credit,|v:H|q(v)*d,f);scale(hs,q,d,f);named_event(hs,xs,n,f);
    assert(named(hs,q,f)*d<=law(xs,n,f)*d) by(nonlinear_arith) requires named(hs,q,f)<=law(xs,n,f);
}

// credit is in cross-multiplied integer units. It can be set from
// lower probability bounds on selected atoms of either arm.
pub proof fn partial_bound<H>(hs:Seq<H>,left:Seq<Batch<H>>,nl:nat,right:Seq<Batch<H>>,nr:nat,
    credit:spec_fn(H)->nat,f:spec_fn(H)->bool)
    requires hs.no_duplicates(),forall|i:int| 0<=i<hs.len() ==> ({
        let h=#[trigger] hs[i];
        &&& credit(h)<=law(left,nl,|v:H|v==h)*law(right,nr,all())
        &&& credit(h)<=law(right,nr,|v:H|v==h)*law(left,nl,all())
    }),
    ensures ({
        let l=law(left,nl,all());let r=law(right,nr,all());let common=named(hs,credit,all());
        &&& law(left,nl,f)*r+common<=l*r+law(right,nr,f)*l
        &&& law(right,nr,f)*l+common<=l*r+law(left,nl,f)*r
    }),
{
    let l=law(left,nl,all());let r=law(right,nr,all());let no=|v:H|!f(v);
    event_credit(hs,left,nl,r,credit,f);event_credit(hs,left,nl,r,credit,no);
    event_credit(hs,right,nr,l,credit,f);event_credit(hs,right,nr,l,credit,no);
    arithmetic(hs,credit,credit,f);complement(left,nl,f);complement(right,nr,f);
    assert(law(left,nl,f)*r+law(left,nl,no)*r==l*r && law(right,nr,f)*l+law(right,nr,no)*l==l*r)
        by(nonlinear_arith) requires law(left,nl,f)+law(left,nl,no)==l,law(right,nr,f)+law(right,nr,no)==r;
}
}
