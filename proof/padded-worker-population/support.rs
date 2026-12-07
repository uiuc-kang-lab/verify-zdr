//! Sufficient local support conditions and exact mass of the independent roster.
use vstd::prelude::*;
use crate::{direct,duplex,finite,noise,odh_traffic as o,probability::Population,product::rows as r,
    second_mix as mix,split_law as sum,stopped as st,two,workers as w};
verus! {
pub open spec fn second_input(worker:w::Worker,prefix:w::Views,i:nat,u:nat)->Seq<u8> {
    let p=worker.law;let n=p.setup(u).public().names;
    let following=(worker.choose)(prefix);
    (p.group.encode)((p.group.dh)((following.callers)(i).ephemeral,n.0))
}
pub open spec fn local_application(worker:w::Worker,prefix:w::Views,i:nat,h:st::History)->duplex::Context {
    let following=(worker.choose)(prefix);
    ((following.policies)(i).application)(h)
}
pub open spec fn supported<P:noise::Primitives>(worker:w::Worker)->bool {
    let p=worker.law;
    &&& direct::represented(p) && p.h==mix::mac::<P>()
    &&& forall|prefix:w::Views,i:nat,u:nat|i<p.contexts && u<r::width(p) ==>
        #[trigger] second_input(worker,prefix,i,u).len()==32
    &&& forall|prefix:w::Views,i:nat,h:st::History|i<p.contexts ==>
        duplex::legal(#[trigger] local_application(worker,prefix,i,h))
}
pub proof fn observer<P:noise::Primitives>(worker:w::Worker,prefix:w::Views,f:two::Observe)
    requires supported::<P>(worker),ensures w::allowed::<P>(worker,prefix,f),
{
    let p=worker.law;let following=(worker.choose)(prefix);
    let y=two::observing(following.policies,f);
    let callers=st::callers(following.callers,y);
    assert forall|i:nat,u:nat|i<p.contexts && u<p.samples*p.samples implies
        #[trigger] o::lawful::<P>(p.group,callers(i),p.setup(u).public().names) by {
        let x=(following.callers)(i);let n=p.setup(u).public().names;
        assert(second_input(worker,prefix,i,u).len()==32);
        assert forall|h:st::History|duplex::legal(#[trigger] (y(i).application)(h)) by {
            let original=local_application(worker,prefix,i,h);
            let observed=(y(i).application)(h);
            assert(duplex::legal(original));
            assert(original.0==observed.0 && original.1==observed.1);
        }
        st::lawful::<P>(p.group,x,y(i),n);
    }
}
pub proof fn roster<P:noise::Primitives>(s:w::Workers)
    requires forall|i:int|0<=i<s.len() ==> #[trigger] supported::<P>(s[i]),
    ensures w::good::<P>(s),
{
    assert forall|i:int,prefix:w::Views,f:two::Observe|0<=i<s.len() implies #[trigger] w::allowed::<P>(s[i],prefix,f)
        by {observer::<P>(s[i],prefix,f);}
}
pub open spec fn worker_mass(p:Population)->nat {r::width(p)*finite::sum(p.contexts,p.weight)}
pub open spec fn mass(s:w::Workers)->nat decreases s.len(){
    if s.len()==0 {1} else {mass(s.drop_last())*worker_mass(s.last().law)}
}
proof fn append_sum(start:nat,n:nat,f:spec_fn(nat)->nat)
    ensures finite::sum(start+n,f)==finite::sum(start,f)+finite::sum(n,|i:nat|f(start+i)),decreases n,
{if n>0 {append_sum(start,(n-1) as nat,f);assert(start+n-1==start+(n-1));}}
proof fn blocks(p:Population,n:nat)
    ensures finite::sum(n*r::width(p),|j:nat|r::weight(p,j))==r::width(p)*finite::sum(n,p.weight),
    decreases n,
{
    let width=r::width(p);let f=|j:nat|r::weight(p,j);
    if n>0 {
        let k=(n-1) as nat;let start=k*width;blocks(p,k);
        assert(n*width==start+width) by(nonlinear_arith) requires n==k+1,start==k*width;
        append_sum(start,width,f);
        let row=|j:nat|f(start+j);let wt=(p.weight)(k);
        assert forall|j:nat|j<width implies #[trigger] row(j)==wt by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse((k*width+j) as int,width as int,k as int,j as int);
        }
        sum::ext(width,row,|_:nat|wt);sum::constant(width,wt);
        assert(width*finite::sum(n,p.weight)==width*finite::sum(k,p.weight)+width*wt)
            by(nonlinear_arith) requires finite::sum(n,p.weight)==finite::sum(k,p.weight)+wt;
    } else {assert(n*width==0 && width*finite::sum(n,p.weight)==0) by(nonlinear_arith)
        requires n==0,finite::sum(n,p.weight)==0;}
}
pub proof fn constant_row(p:Population,k:nat)
    ensures r::sum(p,|_:nat|k)==worker_mass(p)*k,
{
    let weight=|j:nat|r::weight(p,j);let f=r::terms(p,|_:nat|k);
    assert forall|j:nat|j<r::size(p) implies #[trigger] f(j)==k*weight(j) by {
        assert(weight(j)*k==k*weight(j)) by(nonlinear_arith);
    }
    sum::ext(r::size(p),f,|j:nat|k*weight(j));sum::scale(r::size(p),k,weight);blocks(p,p.contexts);
    assert(k*worker_mass(p)==worker_mass(p)*k) by(nonlinear_arith);
}
pub proof fn constant(s:w::Workers,k:nat)
    ensures w::integrate(s,|_:w::Rows|k)==mass(s)*k,
    decreases s.len(),
{
    if s.len()>0 {
        let prior=s.drop_last();let worker=s.last();let p=worker.law;let f=|_:w::Rows|k;
        w::unfold(s,f);constant_row(p,k);
        assert(w::fold(worker,f) =~= (|_:w::Rows|worker_mass(p)*k)) by {
            assert forall|u:w::Rows|#[trigger] w::fold(worker,f)(u)==worker_mass(p)*k by {
                assert((|j:nat|f(u.push(j))) =~= (|_:nat|k));
            }
        }
        constant(prior,worker_mass(p)*k);
        assert(mass(prior)*(worker_mass(p)*k)==mass(s)*k) by(nonlinear_arith) requires mass(s)==mass(prior)*worker_mass(p);
    } else {assert(1nat*k==k) by(nonlinear_arith);}
}
pub proof fn normalization(s:w::Workers)
    ensures w::integrate(s,|_:w::Rows|1nat)==mass(s),
{constant(s,1);assert(mass(s)*1nat==mass(s)) by(nonlinear_arith);}
}
