//! Condition on retained strategy coins before comparing complete transcripts.
use crate::{read_history_law as hist,read_progress_forecast as r,
    progress_forecast as t,isolated_stream as st,joint as j};
use vstd::prelude::*;

verus! {
pub type H<O>=j::History<r::Row<O>>;
#[verifier::reject_recursive_types(O)]
pub struct Case<A,O,F,N,K,V> {
    pub weight:real, pub env:j::Env<r::Row<O>,st::Request>, pub host:j::Host<r::Row<O>,A>,
    pub labels:Seq<H<O>>, pub actual:spec_fn(H<O>)->nat, pub ideal:Seq<hist::Tape<F,N,K,V>>,
}
pub type Test<O>=spec_fn(nat,H<O>)->bool;
pub struct Score {pub left:real,pub right:real,pub gap:real}

pub open spec fn valid<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    x:Case<A,O,F,N,K,V>,slack:nat)->bool {
    let bs=hist::batches(p,fun,b,x.env,x.host,x.ideal,slack);
    x.weight>=0real && (x.weight>0real ==> x.labels.no_duplicates() &&
        hist::named(x.labels,x.actual,hist::all())>0 && hist::law(bs,t::ways(16,slack),hist::all())>0)
}
pub open spec fn choose_test<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    x:Case<A,O,F,N,K,V>,slack:nat)->spec_fn(H<O>)->bool {
    let bs=hist::batches(p,fun,b,x.env,x.host,x.ideal,slack);let n=t::ways(16,slack);
    let l=hist::named(x.labels,x.actual,hist::all());let i=hist::law(bs,n,hist::all());
    hist::optimal_event(x.labels,x.actual,hist::column(p,fun,b,x.env,x.host,x.ideal,slack),l,i)
}
pub open spec fn unit_gap<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    x:Case<A,O,F,N,K,V>,slack:nat)->real {
    let bs=hist::batches(p,fun,b,x.env,x.host,x.ideal,slack);let n=t::ways(16,slack);
    let l=hist::named(x.labels,x.actual,hist::all());let i=hist::law(bs,n,hist::all());
    let q=hist::column(p,fun,b,x.env,x.host,x.ideal,slack);
    let c=hist::common_units(x.labels,x.actual,q,l,i);
    let total=(l*i) as real;(total-c as real)/total
}
pub open spec fn score<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    x:Case<A,O,F,N,K,V>,slack:nat,test:spec_fn(H<O>)->bool)->Score {
    if x.weight==0real {Score{left:0real,right:0real,gap:0real}} else {
        let bs=hist::batches(p,fun,b,x.env,x.host,x.ideal,slack);let n=t::ways(16,slack);
        let l=hist::named(x.labels,x.actual,hist::all());let i=hist::law(bs,n,hist::all());
        let scale=x.weight/((l*i) as real);
        Score{left:scale*((hist::named(x.labels,x.actual,test)*i) as real),
            right:scale*((hist::law(bs,n,test)*l) as real),gap:x.weight*unit_gap(p,fun,b,x,slack)}
    }
}
proof fn one<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    x:Case<A,O,F,N,K,V>,slack:nat,test:spec_fn(H<O>)->bool)
    requires valid(p,fun,b,x,slack),
    ensures ({
        let v=score(p,fun,b,x,slack,test);let opt=score(p,fun,b,x,slack,choose_test(p,fun,b,x,slack));
        &&& -v.gap<=v.left-v.right<=v.gap
        &&& opt.left-opt.right==v.gap
    }),
{
    if x.weight>0real {
        hist::application(p,fun,b,x.env,x.host,x.ideal,slack,x.labels,x.actual,test);
        let bs=hist::batches(p,fun,b,x.env,x.host,x.ideal,slack);let n=t::ways(16,slack);
        let l=hist::named(x.labels,x.actual,hist::all());let i=hist::law(bs,n,hist::all());
        let total=l*i;
        let q=hist::column(p,fun,b,x.env,x.host,x.ideal,slack);
        let c=hist::common_units(x.labels,x.actual,q,l,i);
        let best=choose_test(p,fun,b,x,slack);
        assert(best =~= (|h:H<O>|x.labels.contains(h) && (x.actual)(h)*i>
            hist::weighted_atoms(p,fun,b,x.env,x.host,x.ideal,h,slack)*l));
        let a=hist::named(x.labels,x.actual,test)*i;let d=hist::law(bs,n,test)*l;
        let e=hist::named(x.labels,x.actual,best)*i;let f=hist::law(bs,n,best)*l;
        let scale=x.weight/(total as real);
        assert(total>0) by(nonlinear_arith) requires l>0,i>0,total==l*i;
        assert(scale>=0real) by(nonlinear_arith) requires total>0,x.weight>=0real,scale==x.weight/(total as real);
        assert(a+c<=total+d);assert(d+c<=total+a);assert(e+c==total+f);
        assert(x.weight*unit_gap(p,fun,b,x,slack)==scale*(total as real-c as real)) by(nonlinear_arith)
            requires total>0,scale==x.weight/(total as real),unit_gap(p,fun,b,x,slack)==(total as real-c as real)/(total as real);
        assert(scale*(a as real)-scale*(d as real)<=scale*(total as real-c as real) &&
            scale*(d as real)-scale*(a as real)<=scale*(total as real-c as real) &&
            scale*(e as real)-scale*(f as real)==scale*(total as real-c as real)) by(nonlinear_arith)
            requires scale>=0real,a+c<=total+d,d+c<=total+a,e+c==total+f;
    }
}
pub open spec fn mix<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    xs:Seq<Case<A,O,F,N,K,V>>,slack:nat,test:Test<O>)->Score decreases xs.len(),
{
    if xs.len()==0 {Score{left:0real,right:0real,gap:0real}} else {
        let k=(xs.len()-1) as nat;let pre=mix(p,fun,b,xs.drop_last(),slack,test);
        let next=score(p,fun,b,xs.last(),slack,|h|test(k,h));
        Score{left:pre.left+next.left,right:pre.right+next.right,gap:pre.gap+next.gap}
    }
}
proof fn mixture_bound<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    xs:Seq<Case<A,O,F,N,K,V>>,slack:nat,test:Test<O>,best:Test<O>)
    requires forall|i:int| 0<=i<xs.len() ==> valid(p,fun,b,#[trigger] xs[i],slack),
        forall|i:nat,h:H<O>| i<xs.len() ==> #[trigger] best(i,h)==choose_test(p,fun,b,xs[i as int],slack)(h),
    ensures ({
        let v=mix(p,fun,b,xs,slack,test);let opt=mix(p,fun,b,xs,slack,best);
        &&& -v.gap<=v.left-v.right<=v.gap
        &&& opt.left-opt.right==v.gap
    }),
    decreases xs.len(),
{
    if xs.len()>0 {
        let pre=xs.drop_last();let k=(xs.len()-1) as nat;let x=xs.last();
        assert forall|i:int| 0<=i<pre.len() implies #[trigger] pre[i]==xs[i] by {};
        mixture_bound(p,fun,b,pre,slack,test,best);
        assert(x==xs[k as int]);
        assert((|h:H<O>|best(k,h)) =~= choose_test(p,fun,b,x,slack));
        one(p,fun,b,x,slack,|h|test(k,h));
    }
}

pub open spec fn weight<A,O,F,N,K,V>(xs:Seq<Case<A,O,F,N,K,V>>)->real decreases xs.len() {
    if xs.len()==0 {0real} else {weight(xs.drop_last())+xs.last().weight}
}
pub open spec fn average<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    xs:Seq<Case<A,O,F,N,K,V>>,slack:nat)->real decreases xs.len(),
{
    if xs.len()==0 {0real} else {let x=xs.last();
        average(p,fun,b,xs.drop_last(),slack)+if x.weight==0real {0real} else {x.weight*unit_gap(p,fun,b,x,slack)}}
}
proof fn average_bound<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    xs:Seq<Case<A,O,F,N,K,V>>,slack:nat,test:Test<O>,limit:real)
    requires forall|i:int| 0<=i<xs.len() ==> ({
        let x=#[trigger] xs[i];valid(p,fun,b,x,slack) && (x.weight>0real ==> unit_gap(p,fun,b,x,slack)<=limit)
    }),
    ensures mix(p,fun,b,xs,slack,test).gap==average(p,fun,b,xs,slack)<=weight(xs)*limit,
    decreases xs.len(),
{
    if xs.len()>0 {
        let pre=xs.drop_last();let k=(xs.len()-1) as nat;let x=xs.last();assert(x==xs[k as int]);
        assert forall|i:int| 0<=i<pre.len() implies #[trigger] pre[i]==xs[i] by {};
        average_bound(p,fun,b,pre,slack,test,limit);
        let g=unit_gap(p,fun,b,x,slack);
        assert(x.weight*g<=x.weight*limit) by(nonlinear_arith)
            requires x.weight>=0real,x.weight>0real ==> g<=limit;
        assert((weight(pre)+x.weight)*limit==weight(pre)*limit+x.weight*limit) by(nonlinear_arith);
    }
}
pub proof fn randomized<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    xs:Seq<Case<A,O,F,N,K,V>>,slack:nat,test:Test<O>,limit:real)
    requires weight(xs)==1real,forall|i:int| 0<=i<xs.len() ==> ({
        let x=#[trigger] xs[i];valid(p,fun,b,x,slack) && (x.weight>0real ==> unit_gap(p,fun,b,x,slack)<=limit)
    }),
    ensures ({
        let v=mix(p,fun,b,xs,slack,test);let gap=average(p,fun,b,xs,slack);
        let best=|i:nat,h:H<O>|choose_test(p,fun,b,xs[i as int],slack)(h);
        let opt=mix(p,fun,b,xs,slack,best);
        &&& -gap<=v.left-v.right<=gap<=limit
        &&& opt.left-opt.right==gap
    }),
{
    let best=|i:nat,h:H<O>|choose_test(p,fun,b,xs[i as int],slack)(h);
    mixture_bound(p,fun,b,xs,slack,test,best);
    average_bound(p,fun,b,xs,slack,test,limit);
}

// Compare policies only along the prefixes of a candidate complete row
// sequence. At its end, only the environment's stop/continue decision
// matters for membership of this transcript.
pub open spec fn agrees<P,U,A>(e:j::Env<P,U>,f:j::Host<P,A>,e2:j::Env<P,U>,f2:j::Host<P,A>,
    h:j::History<P>,tail:j::History<P>)->bool decreases tail.len(),
{
    if tail.len()==0 {e(h).is_some()==e2(h).is_some()}
    else {
        let cmd=e(h);
        &&& cmd==e2(h)
        &&& cmd matches Some((_,signal)) ==> f(j::host_history(h),signal)==f2(j::host_history(h),signal)
        &&& agrees(e,f,e2,f2,h.push(tail.first()),tail.drop_first())
    }
}
pub proof fn real_replay<S,C,P,U,A>(world:j::World<S,C,P,U,A>,e:j::Env<P,U>,f:j::Host<P,A>,
    e2:j::Env<P,U>,f2:j::Host<P,A>,state:S,h:j::History<P>,tail:j::History<P>,coins:Seq<C>)
    requires agrees(e,f,e2,f2,h,tail),j::run(world,e,f,state,h,coins)==h+tail,
    ensures j::run(world,e2,f2,state,h,coins)==h+tail,
    decreases coins.len(),
{
    if coins.len()>0 && e(h).is_some() {
        let cmd=e(h).unwrap();let (s,row)=j::advance(world,f,state,h,cmd,coins[0]);
        j::retains(world,e,f,s,h.push(row),coins.skip(1));
        assert(h.push(row).is_prefix_of(h+tail));assert(h.push(row)[h.len() as int]==row);
        assert((h+tail)[h.len() as int]==tail.first());assert(row==tail.first());
        assert(h.push(row)+tail.drop_first() =~= h+tail);
        real_replay(world,e,f,e2,f2,s,h.push(row),tail.drop_first(),coins.skip(1));
    } else if coins.len()>0 {assert(tail.len()==0);}
}
proof fn scan_replay<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    e:j::Env<r::Row<O>,st::Request>,f:j::Host<r::Row<O>,A>,e2:j::Env<r::Row<O>,st::Request>,f2:j::Host<r::Row<O>,A>,
    fs:F,ms:N,h:H<O>,tail:H<O>,low:nat,coins:Seq<(K,V)>)
    requires agrees(e,f,e2,f2,h,tail),
    ensures hist::scan(p,fun,b,e,f,fs,ms,h,tail,low,coins)==hist::scan(p,fun,b,e2,f2,fs,ms,h,tail,low,coins),
    decreases tail.len(),
{
    if tail.len()>0 && coins.len()>0 && e(h).is_some() {
        let cmd=e(h).unwrap();let a=f(j::host_history(h),cmd.1);
        let (z,residual,private)=j::ideal(p,fun,b)((fs,ms),cmd.0,a,coins[0]);let row=tail.first();
        if row.signal==cmd.1 && row.public.1==residual && row.private==private {
            scan_replay(p,fun,b,e,f,e2,f2,z.0,z.1,h.push(row),tail.drop_first(),low+row.public.0,coins.skip(1));
        }
    }
}
proof fn same_atom<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    e:j::Env<r::Row<O>,st::Request>,f:j::Host<r::Row<O>,A>,e2:j::Env<r::Row<O>,st::Request>,f2:j::Host<r::Row<O>,A>,
    xs:Seq<hist::Tape<F,N,K,V>>,h:H<O>,slack:nat)
    requires agrees(e,f,e2,f2,seq![],h),
    ensures hist::weighted_atoms(p,fun,b,e,f,xs,h,slack)==hist::weighted_atoms(p,fun,b,e2,f2,xs,h,slack),
    decreases xs.len(),
{
    if xs.len()>0 {
        let x=xs.last();scan_replay(p,fun,b,e,f,e2,f2,x.fs,x.ms,seq![],h,0,x.coins);
        same_atom(p,fun,b,e,f,e2,f2,xs.drop_last(),h,slack);
    }
}
// Total ticket mass per tape is strategy-independent, including on stops.
proof fn ideal_total<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    e:j::Env<r::Row<O>,st::Request>,f:j::Host<r::Row<O>,A>,e2:j::Env<r::Row<O>,st::Request>,f2:j::Host<r::Row<O>,A>,
    xs:Seq<hist::Tape<F,N,K,V>>,slack:nat)
    ensures ({
        let n=t::ways(16,slack);
        hist::law(hist::batches(p,fun,b,e,f,xs,slack),n,hist::all())==
            hist::law(hist::batches(p,fun,b,e2,f2,xs,slack),n,hist::all())
    }),
    decreases xs.len(),
{
    if xs.len()>0 {
        let n=t::ways(16,slack);let a=hist::batches(p,fun,b,e,f,xs,slack);let d=hist::batches(p,fun,b,e2,f2,xs,slack);
        assert(a.drop_last() =~= hist::batches(p,fun,b,e,f,xs.drop_last(),slack));
        assert(d.drop_last() =~= hist::batches(p,fun,b,e2,f2,xs.drop_last(),slack));
        assert(a.last()==a[xs.len()-1] && d.last()==d[xs.len()-1]);
        crate::read_ticket_mass::constant(hist::select(a.last(),hist::all()),n,true);
        crate::read_ticket_mass::constant(hist::select(d.last(),hist::all()),n,true);
        ideal_total(p,fun,b,e,f,e2,f2,xs.drop_last(),slack);
    }
}
proof fn equal_named<H>(hs:Seq<H>,a:spec_fn(H)->nat,b:spec_fn(H)->nat)
    requires forall|i:int| 0<=i<hs.len() ==> a(#[trigger] hs[i])==b(hs[i]),
    ensures hist::named(hs,a,hist::all())==hist::named(hs,b,hist::all()),
    decreases hs.len(),
{
    if hs.len()>0 {let pre=hs.drop_last();assert(hs.last()==hs[hs.len()-1]);
        assert forall|i:int| 0<=i<pre.len() implies #[trigger] pre[i]==hs[i] by {};equal_named(pre,a,b);}
}
pub proof fn policy_class<A,O,F,N,V,K,D,L>(
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    x:Case<A,O,F,N,K,V>,slack:nat,e2:j::Env<r::Row<O>,st::Request>,f2:j::Host<r::Row<O>,A>)
    requires forall|i:int| 0<=i<x.labels.len() ==> agrees(x.env,x.host,e2,f2,seq![],#[trigger] x.labels[i]),
    ensures unit_gap(p,fun,b,x,slack)==unit_gap(p,fun,b,Case{env:e2,host:f2,..x},slack),
{
    ideal_total(p,fun,b,x.env,x.host,e2,f2,x.ideal,slack);
    let n=t::ways(16,slack);let i=hist::law(hist::batches(p,fun,b,x.env,x.host,x.ideal,slack),n,hist::all());
    let l=hist::named(x.labels,x.actual,hist::all());
    let a=hist::intersection(x.actual,hist::column(p,fun,b,x.env,x.host,x.ideal,slack),l,i);
    let d=hist::intersection(x.actual,hist::column(p,fun,b,e2,f2,x.ideal,slack),l,i);
    assert forall|j:int| 0<=j<x.labels.len() implies a(#[trigger] x.labels[j])==d(x.labels[j]) by {
        same_atom(p,fun,b,x.env,x.host,e2,f2,x.ideal,x.labels[j],slack);
    }
    equal_named(x.labels,a,d);
}
}
