use vstd::prelude::*;
use crate::aliases::{self,Atom};
use crate::quotient::{alphabet,offset,same_quotient,classify};

verus! {
pub open spec fn arity(x:nat)->nat {if x<=offset(){2}else{1}}
pub open spec fn mass(xs:Seq<Atom>,x:nat)->nat decreases xs.len(),
{if xs.len()==0{0}else{let a=xs.last();mass(xs.drop_last(),x)+
    if same_quotient(a.index,x){a.weight}else{0}}}
pub open spec fn masses(xs:Seq<Atom>,h:Seq<nat>)->nat decreases h.len(),
{if h.len()==0{0}else{masses(xs,h.drop_last())+mass(xs,h.last())}}
pub open spec fn excess(xs:Seq<Atom>,h:Seq<nat>)->nat decreases h.len(),
{if h.len()==0{0}else{let x=h.last();let actual=alphabet()*mass(xs,x);
    let nominal=aliases::weight(xs)*arity(x);
    excess(xs,h.drop_last())+if actual>nominal{(actual-nominal) as nat}else{0}}}
pub open spec fn valid(xs:Seq<Atom>)->bool decreases xs.len(),
{xs.len()==0 || (xs.last().index<alphabet() && valid(xs.drop_last()))}

proof fn one(xs:Seq<Atom>,x:nat)
    requires x<alphabet(),valid(xs),
    ensures mass(xs,x)==aliases::atom(xs,x)+if x<=offset(){aliases::atom(xs,(offset()-x) as nat)}else{0},
    decreases xs.len(),
{
    if xs.len()>0{
        let i=xs.last().index;
        one(xs.drop_last(),x);classify(i,x);
        if x<=offset(){assert(x!=(offset()-x) as nat);}
    }
}
pub proof fn public_price(xs:Seq<Atom>,h:Seq<nat>)
    requires valid(xs),aliases::clean(h),
    ensures aliases::hits(xs,aliases::blocked(h))==masses(xs,h),
        alphabet()*masses(xs,h)<=aliases::weight(xs)*(h.len()+aliases::reflected(h))+excess(xs,h),
    decreases h.len(),
{
    if h.len()>0{
        let p=h.drop_last();let x=h.last();let b=aliases::blocked(p);
        public_price(xs,p);one(xs,x);aliases::membership(p,x);
        aliases::add_index(xs,b,x);
        if x<=offset(){
            let y=(offset()-x) as nat;
            aliases::same_hits(p,x,y);aliases::membership(p,y);aliases::push(b,x,y);
            aliases::add_index(xs,b.push(x),y);
        }
        let n=h.len()+aliases::reflected(h);let old=p.len()+aliases::reflected(p);
        assert(n==old+arity(x));
        assert(aliases::weight(xs)*n==aliases::weight(xs)*old+aliases::weight(xs)*arity(x)) by(nonlinear_arith)
            requires n==old+arity(x);
        assert(alphabet()*masses(xs,h)==alphabet()*masses(xs,p)+alphabet()*mass(xs,x)) by(nonlinear_arith)
            requires masses(xs,h)==masses(xs,p)+mass(xs,x);
    }else{aliases::empty_hits(xs,aliases::blocked(h));}
}
}
