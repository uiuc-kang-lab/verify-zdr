// Matching closed public histories contribute the same ballot in both complete experiments.
pub mod closed_public_application {
use super::*;
use causal_coin_tree::{Tape,fair,fair_support};
use device_prefix::{Own,normalized,projects,endpoints::{self,End,Prefix}};
use measured_application::{self as app,Viewer,accept,experiment};
use measured_history_overlap::{self as cells,Keys,Select,Table};
use trial_sampling::{Horizon,Sampling,sample};
use confined_boundary::receipt_channel_hybrid::guess;

verus! {
proof fn binary<X>(xs:Law<X>,f:spec_fn(X)->nat)
    requires forall|x:X|#[trigger]f(x)<=1,
    ensures expectation(xs,f)<=weight(xs),decreases xs.len(),
{
    if xs.len()>0{
        binary(xs.drop_last(),f);let (x,w)=xs.last();
        assert(f(x)<=1);
        if f(x)==0{assert(w*f(x)==0) by(nonlinear_arith) requires f(x)==0;}else{
            assert(f(x)==1);assert(w*f(x)==w) by(nonlinear_arith) requires f(x)==1;
        }
    }
}
// A row selected by yes contributes q successes; a row selected by no contributes q failures.
proof fn ballots<S,V>(xs:Law<End<S,V>>,f:spec_fn(End<S,V>)->nat,yes:Select<V>,no:Select<V>,q:nat)
    requires forall|e:End<S,V>|#[trigger]f(e)<=q && (yes(e.1) ==> f(e)==q) && (no(e.1) ==> f(e)==0),
    ensures cells::total_where(xs,yes)*q<=expectation(xs,f),
        expectation(xs,f)+cells::total_where(xs,no)*q<=weight(xs)*q,
    decreases xs.len(),
{
    if xs.len()==0{
        assert(cells::total_where(xs,yes)==0 && cells::total_where(xs,no)==0 && expectation(xs,f)==0 && weight(xs)==0);
        assert(0nat*q==0) by(nonlinear_arith);return;
    }
    let prev=xs.drop_last();let(e,w)=xs.last();
    ballots(prev,f,yes,no,q);
    let y=cells::pay::<S,V>(yes)(e);let n=cells::pay::<S,V>(no)(e);
    assert((w*y)*q<=w*f(e)) by(nonlinear_arith) requires y==0 || (y==1 && f(e)==q);
    assert(w*f(e)+(w*n)*q<=w*q) by(nonlinear_arith) requires f(e)<=q, n==0 || (n==1 && f(e)==0);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(q as int,cells::total_where(prev,yes) as int,(w*y) as int);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(q as int,cells::total_where(prev,no) as int,(w*n) as int);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(q as int,weight(prev) as int,w as int);
}
pub open spec fn selected<V>(open:Select<V>,test:Select<V>,vote:bool)->Select<V>{
    |k:Seq<V>|!open(k) && test(k)==vote
}
proof fn split<S,V>(l:Law<End<S,V>>,r:Law<End<S,V>>,keys:Keys<V>,open:Select<V>,test:Select<V>)
    ensures ({
        let yes=selected(open,test,true);let no=selected(open,test,false);
        &&& cells::overlap(l,r,keys,|k:Seq<V>|!open(k))==cells::overlap(l,r,keys,yes)+cells::overlap(l,r,keys,no)
        &&& forall|b:bool| {
            let sel=#[trigger]selected(open,test,b);
            cells::overlap(l,r,keys,sel)<=cells::per_history(l,keys,sel) && cells::overlap(l,r,keys,sel)<=cells::per_history(r,keys,sel)
        }
    }),decreases keys.len(),
{
    if keys.len()>0{
        let prev=keys.drop_last();let k=keys.last();split(l,r,prev,open,test);
        assert forall|b:bool| {
            let sel=#[trigger]selected(open,test,b);
            cells::overlap(l,r,keys,sel)<=cells::per_history(l,keys,sel) && cells::overlap(l,r,keys,sel)<=cells::per_history(r,keys,sel)
        } by{
            let sel=selected(open,test,b);
            assert(cells::overlap(l,r,prev,sel)<=cells::per_history(l,prev,sel) &&
                cells::overlap(l,r,prev,sel)<=cells::per_history(r,prev,sel));
        }
    }
}
proof fn arm<S,V,I,X,C,P,U,A>(p:Prefix<S,V,I>,own:Own<S,I,V>,side:bool,w:World<X,C,P,U,A>,
    sampler:Sampling<End<S,V>,X,C>,v:Viewer<V,P,U,A>,h:Horizon,keys:Keys<V>)
    requires normalized(p.kernel,p.width),projects(p.kernel,own,side),keys.no_duplicates(),
    ensures ({
        let ends=p.actual(own);let out=experiment(p,own,w,sampler,v,h);let q=weight(fair(h.bits()));
        let test=|k:Seq<V>|(v.test)(k,Seq::empty());
        &&& weight(out)==p.total()*q && accept(v,out)<=weight(out)
        &&& cells::per_history(ends,keys,selected(p.handoff,test,true))*q<=accept(v,out)
        &&& accept(v,out)+cells::per_history(ends,keys,selected(p.handoff,test,false))*q<=weight(out)
    }),
{
    let xs=p.actual(own);let q=weight(fair(h.bits()));let value=app::payoff(p,w,sampler,v,h);
    let test=|k:Seq<V>|(v.test)(k,Seq::empty());
    let yes=selected(p.handoff,test,true);let no=selected(p.handoff,test,false);
    let y=cells::inside(keys,yes);let n=cells::inside(keys,no);
    assert forall|e:End<S,V>| #[trigger]value(e)<=q && (y(e.1) ==> value(e)==q) && (n(e.1) ==> value(e)==0) by{
        if (p.handoff)(e.1){
            let f=|b:Tape|bit(w,sample(sampler,v.bind(),h,e,b));assert forall|b:Tape|#[trigger]f(b)<=1 by{};
            binary(fair(h.bits()),f);
        }
    }
    cells::group(xs,keys,yes);cells::group(xs,keys,no);
    ballots(xs,value,y,n,q);
    p.actual_value(own,value);p.actual_weight(own,side);app::observation(p,own,side,w,sampler,v,h);
}
pub open spec fn guarantee(a:nat,b:nat,w:nat,total:nat,common:nat,q:nat)->bool{
    let bound=(total-common) as nat*q;
    &&& common<=total && w==total*q && a<=w && b<=w
    &&& a<=b+bound && b<=a+bound && guess(a,b,w)<=w+bound && guess(b,a,w)<=w+bound
}
// A list of distinct public cells may be partial. Missing cells simply earn no shared ballots.
pub proof fn listed<S,V,I,X,Y,C,D,P,U,A>(p:Prefix<S,V,I>,left:Own<S,I,V>,right:Own<S,I,V>,v:Viewer<V,P,U,A>,
    wl:World<X,C,P,U,A>,wr:World<Y,D,P,U,A>,sl:Sampling<End<S,V>,X,C>,sr:Sampling<End<S,V>,Y,D>,h:Horizon,keys:Keys<V>)
    requires normalized(p.kernel,p.width),projects(p.kernel,left,true),projects(p.kernel,right,false),keys.no_duplicates(),
    ensures ({
        let l=experiment(p,left,wl,sl,v,h);let r=experiment(p,right,wr,sr,v,h);let q=finite_oracle::power(2,h.bits());
        let c=cells::overlap(p.actual(left),p.actual(right),keys,|k:Seq<V>|!(p.handoff)(k));
        &&& weight(l)==weight(r) && guarantee(accept(v,l),accept(v,r),weight(l),p.total(),c,q)
    }),
{
    fair_support(h.bits());let q=weight(fair(h.bits()));let t=p.total();let w=t*q;
    let l=p.actual(left);let r=p.actual(right);let test=|k:Seq<V>|(v.test)(k,Seq::empty());
    let yes=selected(p.handoff,test,true);let no=selected(p.handoff,test,false);
    let a=accept(v,experiment(p,left,wl,sl,v,h));let b=accept(v,experiment(p,right,wr,sr,v,h));
    let y=cells::overlap(l,r,keys,yes);let n=cells::overlap(l,r,keys,no);
    let c=cells::overlap(l,r,keys,|k:Seq<V>|!(p.handoff)(k));
    arm(p,left,true,wl,sl,v,h,keys);arm(p,right,false,wr,sr,v,h,keys);
    split(l,r,keys,p.handoff,test);
    assert(y*q<=a && y*q<=b && a+n*q<=w && b+n*q<=w) by{
        vstd::arithmetic::mul::lemma_mul_inequality(y as int,cells::per_history(l,keys,yes) as int,q as int);
        vstd::arithmetic::mul::lemma_mul_inequality(y as int,cells::per_history(r,keys,yes) as int,q as int);
        vstd::arithmetic::mul::lemma_mul_inequality(n as int,cells::per_history(l,keys,no) as int,q as int);
        vstd::arithmetic::mul::lemma_mul_inequality(n as int,cells::per_history(r,keys,no) as int,q as int);
    }
    assert(q>0);
    assert(c<=t) by(nonlinear_arith) requires q>0,c==y+n,y*q<=a,a+n*q<=t*q;
    assert(t*q==y*q+n*q+((t-c) as nat)*q) by(nonlinear_arith) requires c<=t,c==y+n;
}
pub proof fn complete<S,V,I,X,Y,C,D,P,U,A>(p:Prefix<S,V,I>,left:Own<S,I,V>,right:Own<S,I,V>,v:Viewer<V,P,U,A>,
    wl:World<X,C,P,U,A>,wr:World<Y,D,P,U,A>,sl:Sampling<End<S,V>,X,C>,sr:Sampling<End<S,V>,Y,D>,h:Horizon)
    requires normalized(p.kernel,p.width),projects(p.kernel,left,true),projects(p.kernel,right,false),
    ensures ({
        let l=experiment(p,left,wl,sl,v,h);let r=experiment(p,right,wr,sr,v,h);let q=finite_oracle::power(2,h.bits());
        let x=p.actual(left);let y=p.actual(right);
        let c=cells::overlap(x,y,cells::support(x+y),|k:Seq<V>|!(p.handoff)(k));
        &&& p.stopped()<=c && weight(l)==weight(r) && guarantee(accept(v,l),accept(v,r),weight(l),p.total(),c,q)
    }),
{
    cells::measured(p,left,right);
    listed(p,left,right,v,wl,wr,sl,sr,h,cells::support(p.actual(left)+p.actual(right)));
}
proof fn table_overlap<S,V>(l:Law<End<S,V>>,r:Law<End<S,V>>,a:Table<V>,b:Table<V>,keys:Keys<V>,sel:Select<V>)
    requires cells::represents(l,a),cells::represents(r,b),
    ensures cells::overlap(l,r,keys,sel)==cells::common(a,b,keys,sel),decreases keys.len(),
{
    if keys.len()>0{
        table_overlap(l,r,a,b,keys.drop_last(),sel);let k=keys.last();
        assert(cells::amount(a,k)==cells::count(l,k));assert(cells::amount(b,k)==cells::count(r,k));
    }
}
pub proof fn represented<S,V,I,X,Y,C,D,P,U,A>(p:Prefix<S,V,I>,left:Own<S,I,V>,right:Own<S,I,V>,v:Viewer<V,P,U,A>,
    wl:World<X,C,P,U,A>,wr:World<Y,D,P,U,A>,sl:Sampling<End<S,V>,X,C>,sr:Sampling<End<S,V>,Y,D>,h:Horizon,
    keys:Keys<V>,a:Table<V>,b:Table<V>)
    requires normalized(p.kernel,p.width),projects(p.kernel,left,true),projects(p.kernel,right,false),keys.no_duplicates(),
        cells::represents(p.actual(left),a),cells::represents(p.actual(right),b),
    ensures ({
        let l=experiment(p,left,wl,sl,v,h);let r=experiment(p,right,wr,sr,v,h);
        let c=cells::common(a,b,keys,|k:Seq<V>|!(p.handoff)(k));let q=finite_oracle::power(2,h.bits());
        &&& weight(l)==weight(r) && guarantee(accept(v,l),accept(v,r),weight(l),p.total(),c,q)
    }),
{
    listed(p,left,right,v,wl,wr,sl,sr,h,keys);
    table_overlap(p.actual(left),p.actual(right),a,b,keys,|k:Seq<V>|!(p.handoff)(k));
}

}
}
