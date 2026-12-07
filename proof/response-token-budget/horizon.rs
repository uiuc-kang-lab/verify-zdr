//! Accumulate local joint-return coverage only along the surviving history.
use crate::adaptive_law::{self as law,Pair,Pairs,Test,sum,volume};
use vstd::prelude::*;

verus! {

pub open spec fn agrees<L,R,T>(p:Pair<L,R,T>)->bool {p.0.1.is_some() && p.0.1==p.1.1}

pub open spec fn overlaps<L,R,T>(ps:Seq<Pair<L,R,T>>)->nat {
    sum(ps,|v:Pair<L,R,T>|if agrees(v){1nat}else{0nat})
}

pub open spec fn product(keep:spec_fn(nat)->nat,d:nat)->nat
    decreases d,
{if d==0 {1} else {keep(d)*product(keep,(d-1) as nat)}}

/// Each level supplies a lower bound on how many complete joint returns agree.
/// The certificate is required only before a stop, and only at matched children.
pub open spec fn covers<L,R,T>(p:Pairs<L,R,T>,x:L,y:R,h:Seq<T>,stop:Test<T>,
    n:nat,keep:spec_fn(nat)->nat,d:nat)->bool
    decreases d,
{
    d==0 || stop(h) || ({
        let rows=p(x,y,h);
        &&& rows.len()==n && overlaps(rows)>=keep(d)
        &&& forall|i:int|0<=i<rows.len() && agrees(#[trigger] rows[i]) ==>
            covers(p,rows[i].0.0,rows[i].1.0,h.push(rows[i].0.1.unwrap()),stop,n,keep,(d-1) as nat)
    })
}

proof fn scale_le(a:nat,b:nat,c:nat,d:nat)
    requires a<=b,c<=d,
    ensures a*c<=b*d,
{assert(a*c<=b*d) by(nonlinear_arith) requires a<=b,c<=d,a>=0,c>=0;}

proof fn product_bound(n:nat,keep:spec_fn(nat)->nat,d:nat)
    requires forall|k:nat| 0<k<=d ==> #[trigger] keep(k)<=n,
    ensures product(keep,d)<=volume(n,d),
    decreases d,
{
    if d>0 {let k=(d-1) as nat;product_bound(n,keep,k);
        scale_le(keep(d),n,product(keep,k),volume(n,k));}
}

proof fn add_rows<L,R,T>(ps:Seq<Pair<L,R,T>>,cost:spec_fn(Pair<L,R,T>)->nat,unit:nat,saved:nat)
    requires forall|i:int|0<=i<ps.len() ==> #[trigger] cost(ps[i])+(if agrees(ps[i]){saved}else{0nat})<=unit,
    ensures sum(ps,cost)+overlaps(ps)*saved<=ps.len()*unit,
    decreases ps.len(),
{
    if ps.len()>0 {
        let prev=ps.drop_last();let last=ps.last();
        assert(last==ps[ps.len()-1]);
        assert forall|i:int|0<=i<prev.len() implies #[trigger] cost(prev[i])+(if agrees(prev[i]){saved}else{0nat})<=unit by {
            assert(prev[i]==ps[i]);
        }
        add_rows(prev,cost,unit,saved);
        assert(ps.len()*unit==prev.len()*unit+unit) by(nonlinear_arith) requires ps.len()==prev.len()+1;
        if agrees(last) {
            assert(overlaps(ps)*saved==overlaps(prev)*saved+saved) by(nonlinear_arith)
                requires overlaps(ps)==overlaps(prev)+1;
        }
    } else {assert(ps.len()*unit==0 && overlaps(ps)*saved==0) by(nonlinear_arith)
        requires ps.len()==0,overlaps(ps)==0;}
}

pub proof fn bounded<L,R,T>(p:Pairs<L,R,T>,x:L,y:R,h:Seq<T>,stop:Test<T>,n:nat,keep:spec_fn(nat)->nat,d:nat)
    requires forall|k:nat|0<k<=d ==> #[trigger] keep(k)<=n,
        covers(p,x,y,h,stop,n,keep,d),
    ensures law::charge(p,x,y,stop,h,n,d)+product(keep,d)<=volume(n,d),
    decreases d,
{
    reveal(law::charge);reveal(law::edge);reveal(covers);
    if d>0 && !stop(h) {
        let k=(d-1) as nat;let ps=p(x,y,h);let cost=law::edge(p,stop,h,n,k);
        let saved=product(keep,k);let unit=volume(n,k);
        assert forall|i:int|0<=i<ps.len() implies #[trigger] cost(ps[i])+(if agrees(ps[i]){saved}else{0nat})<=unit by {
            let v=ps[i];
            if agrees(v) {bounded(p,v.0.0,v.1.0,h.push(v.0.1.unwrap()),stop,n,keep,k);}
        }
        add_rows(ps,cost,unit,saved);
        scale_le(keep(d),overlaps(ps),saved,saved);
    } else {product_bound(n,keep,d);}
}


/// Tally each arm on its own tapes. The surviving product bounds their vote gap.
pub proof fn tape_bound<L,R,T>(left:law::Tickets<L,T>,right:law::Tickets<R,T>,x:L,y:R,h:Seq<T>,
    stop:Test<T>,test:Test<T>,ml:law::Missing<L,T>,mr:law::Missing<R,T>,
    n:nat,keep:spec_fn(nat)->nat,d:nat)
    requires n>0,forall|s:L,p:Seq<T>| #[trigger] left(s,p).len()==n,
        forall|s:R,p:Seq<T>| #[trigger] right(s,p).len()==n,
        forall|k:nat|0<k<=d ==> #[trigger] keep(k)<=n,
        covers(crate::paired_law::couple(left,right),x,y,h,stop,n,keep,d),
    ensures ({
        let a=crate::tape_law::tally(n,d,|t:Seq<nat>| crate::tape_law::run(left,x,h,stop,test,ml,t));
        let b=crate::tape_law::tally(n,d,|t:Seq<nat>| crate::tape_law::run(right,y,h,stop,test,mr,t));
        &&& a+product(keep,d)<=b+volume(n,d)
        &&& b+product(keep,d)<=a+volume(n,d)
    }),
{
    crate::tape_law::separate_tapes(left,right,x,y,h,stop,test,ml,mr,n,d);
    bounded(crate::paired_law::couple(left,right),x,y,h,stop,n,keep,d);
}

}
