//! Push the real tape law through the application under the chosen policies.
use crate::{joint as j,read_history_law as hist,read_progress_forecast as r,
    progress_forecast as t,isolated_stream as st,read_strategy_law as policy};
use vstd::prelude::*;

verus! {
pub struct Tape<S,C> {pub weight:nat,pub state:S,pub coins:Seq<C>}
pub type Samples<H>=Seq<(H,nat)>;
pub open spec fn sample<S,C,P,U,A>(w:j::World<S,C,P,U,A>,e:j::Env<P,U>,f:j::Host<P,A>,
    x:Tape<S,C>)->(j::History<P>,nat) {
    if x.weight==0 {(Seq::empty(),0nat)} else {(j::run(w,e,f,x.state,seq![],x.coins),x.weight)}
}
pub open spec fn samples<S,C,P,U,A>(w:j::World<S,C,P,U,A>,e:j::Env<P,U>,f:j::Host<P,A>,
    xs:Seq<Tape<S,C>>)->Samples<j::History<P>> {
    xs.map(|_,x|sample(w,e,f,x))
}
pub open spec fn labels<H>(xs:Samples<H>)->Seq<H> decreases xs.len() {
    if xs.len()==0 {seq![]} else {
        let p=labels(xs.drop_last());let (h,w)=xs.last();
        if w==0 || p.contains(h) {p} else {p.push(h)}
    }
}
pub open spec fn event<H>(xs:Samples<H>,test:spec_fn(H)->bool)->nat decreases xs.len() {
    if xs.len()==0 {0} else {
        let (h,w)=xs.last();event(xs.drop_last(),test)+if test(h) {w} else {0nat}
    }
}
pub open spec fn column<H>(xs:Samples<H>)->spec_fn(H)->nat {
    |h:H|event(xs,|v:H|v==h)
}
proof fn support<H>(xs:Samples<H>,h:H)
    ensures labels(xs).no_duplicates(),labels(xs).contains(h)==(column(xs)(h)>0),
    decreases xs.len(),
{
    if xs.len()>0 {
        let p=xs.drop_last();let ids=labels(p);let (v,w)=xs.last();support(p,h);
        assert(column(xs)(h)==column(p)(h)+if v==h {w} else {0nat});
        assert(ids.push(v).contains(h)==(ids.contains(h) || v==h)) by {
            if ids.push(v).contains(h) {
                let k=choose|k:int|0<=k<ids.push(v).len() && ids.push(v)[k]==h;
                if k<ids.len() {assert(ids[k]==h);}
            } else if v==h {assert(ids.push(v)[ids.len() as int]==h);}
            else if ids.contains(h) {
                let k=choose|k:int|0<=k<ids.len() && ids[k]==h;assert(ids.push(v)[k]==h);
            }
        }
        if w>0 && !ids.contains(v) {
            assert(ids.push(v).no_duplicates()) by {
                assert forall|a:int,b:int| 0<=a<b<ids.push(v).len()
                    implies #[trigger] ids.push(v)[a]!=#[trigger] ids.push(v)[b] by {
                    if b==ids.len() {assert(ids[a]!=v);}
                }
            }
        }
    }
}
// Add a sample's weight once, even if many tapes reach the same view.
proof fn add_sample<H>(hs:Seq<H>,before:spec_fn(H)->nat,after:spec_fn(H)->nat,h:H,w:nat,test:spec_fn(H)->bool)
    requires hs.no_duplicates(),
        forall|v:H| #[trigger] after(v)==before(v)+if v==h {w} else {0nat},
    ensures hist::named(hs,after,test)==hist::named(hs,before,test)+
        if hs.contains(h) && test(h) {w} else {0nat},
    decreases hs.len(),
{
    if hs.len()>0 {
        let pre=hs.drop_last();let last=hs.last();assert(hs =~= pre.push(last));
        assert(!pre.contains(last));add_sample(pre,before,after,h,w,test);
    }
}
pub proof fn pushforward<H>(xs:Samples<H>,test:spec_fn(H)->bool)
    ensures labels(xs).no_duplicates(),hist::named(labels(xs),column(xs),test)==event(xs,test),
    decreases xs.len(),
{
    if xs.len()>0 {
        let pre=xs.drop_last();let (h,w)=xs.last();let ids=labels(pre);
        support(xs,h);support(pre,h);pushforward(pre,test);
        let a=column(pre);let b=column(xs);
        assert forall|v:H| #[trigger] b(v)==a(v)+if v==h {w} else {0nat} by {};
        add_sample(ids,a,b,h,w,test);
        if w>0 && !ids.contains(h) {
            assert(ids.push(h).drop_last() =~= ids);assert(ids.push(h).last()==h);
        }
    }
}

pub proof fn application<S,C,A,O,F,N,V,K,D,L>(w:j::World<S,C,r::Row<O>,st::Request,A>,
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,left:Seq<Tape<S,C>>,right:Seq<hist::Tape<F,N,K,V>>,
    slack:nat,test:j::Test<r::Row<O>>)
    ensures ({
        let x=samples(w,env,host,left);let hs=labels(x);let actual=column(x);
        let bs=hist::batches(p,fun,b,env,host,right,slack);let n=t::ways(16,slack);
        let l=event(x,hist::all());let i=hist::law(bs,n,hist::all());
        let q=hist::column(p,fun,b,env,host,right,slack);
        let c=hist::common_units(hs,actual,q,l,i);let best=hist::optimal_event(hs,actual,q,l,i);
        &&& event(x,test)*i+c<=l*i+hist::law(bs,n,test)*l
        &&& hist::law(bs,n,test)*l+c<=l*i+event(x,test)*i
        &&& event(x,best)*i+c==l*i+hist::law(bs,n,best)*l
    }),
{
    let x=samples(w,env,host,left);let hs=labels(x);let actual=column(x);
    pushforward(x,hist::all());pushforward(x,test);
    let l=event(x,hist::all());let i=hist::law(hist::batches(p,fun,b,env,host,right,slack),t::ways(16,slack),hist::all());
    let q=hist::column(p,fun,b,env,host,right,slack);
    pushforward(x,hist::optimal_event(hs,actual,q,l,i));
    hist::application(p,fun,b,env,host,right,slack,hs,actual,test);
}

proof fn included<H>(xs:Samples<H>,k:int)
    requires 0<=k<xs.len(),xs[k].1>0,
    ensures labels(xs).contains(xs[k].0),
    decreases xs.len(),
{
    let pre=xs.drop_last();let (h,w)=xs.last();let want=xs[k].0;
    if k<pre.len() {assert(pre[k]==xs[k]);included(pre,k);}
    else {assert(xs[k]==xs.last());}
    if w>0 && !labels(pre).contains(h) {
        let ids=labels(pre);
        if want==h {assert(ids.push(h)[ids.len() as int]==want);}
        else {let j=choose|j:int|0<=j<ids.len() && ids[j]==want;assert(ids.push(h)[j]==want);}
    }
}
pub open spec fn generated<S,C,A,O,F,N,K,V>(w:j::World<S,C,r::Row<O>,st::Request,A>,
    e:j::Env<r::Row<O>,st::Request>,f:j::Host<r::Row<O>,A>,left:Seq<Tape<S,C>>,right:Seq<hist::Tape<F,N,K,V>>)
    ->policy::Case<A,O,F,N,K,V> {
    let xs=samples(w,e,f,left);policy::Case{weight:1real,env:e,host:f,labels:labels(xs),actual:column(xs),ideal:right}
}
pub proof fn equivalent<S,C,A,O,F,N,V,K,D,L>(w:j::World<S,C,r::Row<O>,st::Request,A>,
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    e:j::Env<r::Row<O>,st::Request>,f:j::Host<r::Row<O>,A>,e2:j::Env<r::Row<O>,st::Request>,f2:j::Host<r::Row<O>,A>,
    left:Seq<Tape<S,C>>,right:Seq<hist::Tape<F,N,K,V>>,slack:nat)
    requires ({
        let hs=labels(samples(w,e,f,left));
        forall|i:int| 0<=i<hs.len() ==> policy::agrees(e,f,e2,f2,seq![],#[trigger] hs[i])
    }),
    ensures policy::unit_gap(p,fun,b,generated(w,e,f,left,right),slack)==
        policy::unit_gap(p,fun,b,generated(w,e2,f2,left,right),slack),
{
    let xs=samples(w,e,f,left);let other=samples(w,e2,f2,left);let hs=labels(xs);
    assert(xs =~= other) by {
        assert forall|k:int| 0<=k<xs.len() implies #[trigger] xs[k]==other[k] by {
            let x=left[k];
            if x.weight>0 {
                let h=xs[k].0;included(xs,k);
                let j=choose|j:int|0<=j<hs.len() && hs[j]==h;
                assert(Seq::empty()+h =~= h);
                policy::real_replay(w,e,f,e2,f2,x.state,seq![],h,x.coins);
            }
        }
    }
    let rep=generated(w,e,f,left,right);
    policy::policy_class(p,fun,b,rep,slack,e2,f2);
}
}
