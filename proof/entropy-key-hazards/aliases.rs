use crate::quotient::{alphabet,offset,same_quotient,classify};
use vstd::prelude::*;

verus! {
pub open spec fn includes(xs:Seq<nat>,x:nat)->bool
    decreases xs.len(),
{ xs.len()>0 && (xs.last()==x || includes(xs.drop_last(),x)) }

pub open spec fn distinct(xs:Seq<nat>)->bool
    decreases xs.len(),
{ xs.len()==0 || (distinct(xs.drop_last()) && !includes(xs.drop_last(),xs.last())) }

pub open spec fn repeated(prior:Seq<nat>,next:nat)->bool
    decreases prior.len(),
{ prior.len()>0 && (same_quotient(prior.last(),next) || repeated(prior.drop_last(),next)) }

pub open spec fn clean(prior:Seq<nat>)->bool
    decreases prior.len(),
{ prior.len()==0 || (prior.last()<alphabet() && clean(prior.drop_last()) && !repeated(prior.drop_last(),prior.last())) }

/// Ordered list of all indices whose public key has appeared before this draw.
pub open spec fn blocked(prior:Seq<nat>)->Seq<nat>
    decreases prior.len(),
{
    if prior.len()==0 {Seq::empty()} else {
        let x=prior.last(); let b=blocked(prior.drop_last()).push(x);
        if x<=offset() { b.push((offset()-x) as nat) } else { b }
    }
}
pub open spec fn reflected(prior:Seq<nat>)->nat
    decreases prior.len(),
{ if prior.len()==0 {0} else {reflected(prior.drop_last())+if prior.last()<=offset(){1nat}else{0nat}} }

pub proof fn push(xs:Seq<nat>,x:nat,y:nat)
    ensures includes(xs.push(x),y)==(x==y || includes(xs,y)),
        distinct(xs.push(x))==(distinct(xs) && !includes(xs,x)),
{assert(xs.push(x).drop_last() =~= xs);}

pub proof fn membership(prior:Seq<nat>,next:nat)
    requires clean(prior), next<alphabet(),
    ensures includes(blocked(prior),next)==repeated(prior,next),
    decreases prior.len(),
{
    if prior.len()>0{
        let p=prior.drop_last(); let x=prior.last();membership(p,next);
        classify(x,next);
        push(blocked(p),x,next);
        if x<=offset(){push(blocked(p).push(x),(offset()-x) as nat,next);}
    }
}
pub proof fn same_hits(prior:Seq<nat>,x:nat,y:nat)
    requires clean(prior),x<alphabet(),y<alphabet(),x+y==offset(),
    ensures repeated(prior,x)==repeated(prior,y),
    decreases prior.len(),
{
    if prior.len()>0{
        let p=prior.drop_last();let z=prior.last();
        same_hits(p,x,y);classify(z,x);classify(z,y);
    }
}
pub proof fn cardinal(prior:Seq<nat>)
    requires clean(prior),
    ensures distinct(blocked(prior)),blocked(prior).len()==prior.len()+reflected(prior),
    decreases prior.len(),
{
    if prior.len()>0{
        let p=prior.drop_last();let x=prior.last();let b=blocked(p);
        cardinal(p);membership(p,x);push(b,x,x);
        if x<=offset(){
            let y=(offset()-x) as nat;
            assert(x!=y);
            same_hits(p,x,y);membership(p,y);
            push(b,x,y);push(b.push(x),y,y);
        }
    }
}

pub struct Atom{pub index:nat,pub weight:nat}
pub open spec fn weight(xs:Seq<Atom>)->nat decreases xs.len(),
{if xs.len()==0 {0} else {weight(xs.drop_last())+xs.last().weight}}
pub open spec fn atom(xs:Seq<Atom>,i:nat)->nat decreases xs.len(),
{if xs.len()==0 {0} else {atom(xs.drop_last(),i)+if xs.last().index==i{xs.last().weight}else{0}}}
pub open spec fn hits(xs:Seq<Atom>,b:Seq<nat>)->nat decreases xs.len(),
{if xs.len()==0 {0} else {hits(xs.drop_last(),b)+if includes(b,xs.last().index){xs.last().weight}else{0}}}
pub proof fn add_index(xs:Seq<Atom>,b:Seq<nat>,x:nat)
    requires !includes(b,x),
    ensures hits(xs,b.push(x))==hits(xs,b)+atom(xs,x),
    decreases xs.len(),
{
    if xs.len()>0{
        add_index(xs.drop_last(),b,x);push(b,x,xs.last().index);
    }
}
pub open spec fn excess(xs:Seq<Atom>,b:Seq<nat>)->nat decreases b.len(),
{
    if b.len()==0 {0} else {
        let w=weight(xs);let a=alphabet()*atom(xs,b.last());
        excess(xs,b.drop_last())+if a>w {(a-w) as nat}else{0}
    }
}
pub proof fn local_price(xs:Seq<Atom>,b:Seq<nat>)
    requires distinct(b),
    ensures alphabet()*hits(xs,b)<=weight(xs)*b.len()+excess(xs,b),
    decreases b.len(),
{
    if b.len()>0{
        let p=b.drop_last();let x=b.last();assert(p.push(x) =~= b);
        local_price(xs,p);add_index(xs,p,x);
        assert(alphabet()*hits(xs,b)==alphabet()*hits(xs,p)+alphabet()*atom(xs,x)) by(nonlinear_arith)
            requires hits(xs,b)==hits(xs,p)+atom(xs,x);
        assert(weight(xs)*b.len()==weight(xs)*p.len()+weight(xs)) by(nonlinear_arith)
            requires b.len()==p.len()+1;
    }else{
        empty_hits(xs,b);
    }
}
pub proof fn empty_hits(xs:Seq<Atom>,b:Seq<nat>)
    requires b.len()==0, ensures hits(xs,b)==0,decreases xs.len(),
{if xs.len()>0 {empty_hits(xs.drop_last(),b);}}

pub proof fn conditional_price(xs:Seq<Atom>,prior:Seq<nat>)
    requires clean(prior),
    ensures alphabet()*hits(xs,blocked(prior)) <= weight(xs)*(prior.len()+reflected(prior))
            +excess(xs,blocked(prior)),
{
    cardinal(prior);local_price(xs,blocked(prior));
}
}
