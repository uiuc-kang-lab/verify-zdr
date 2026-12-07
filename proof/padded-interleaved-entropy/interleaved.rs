//! Reindex independent entropy cells according to causal requests from overlapping workers.
use vstd::prelude::*;
use crate::count::{self,Tape};
verus! {
pub type History=Seq<(nat,nat)>; // reserved cell label, returned symbol
pub type Next=spec_fn(History,Seq<nat>)->Option<nat>; // index among remaining cells
pub open spec fn active(next:Next,h:History,labels:Seq<nat>)->Option<int> {
    match next(h,labels) {Some(i) if i<labels.len()=>Some(i as int),_=>None}
}
pub open spec fn drop(x:Tape,i:int)->Tape {x.take(i)+x.skip(i+1)}
pub open spec fn put(x:Tape,i:int,v:nat)->Tape {x.take(i)+seq![v]+x.skip(i)}

proof fn undo(x:Tape,i:int,v:nat)
    requires 0<=i<=x.len(),
    ensures put(x,i,v)[i]==v,drop(put(x,i,v),i)==x,put(x,i,v).len()==x.len()+1,
{ assert(drop(put(x,i,v),i) =~= x); }

proof fn restore(x:Tape,i:int)
    requires 0<=i<x.len(),
    ensures put(drop(x,i),i,x[i])==x,drop(x,i).len()+1==x.len(),
{ assert(put(drop(x,i),i,x[i]) =~= x); }

// Convert reserved, address-indexed symbols into the order in which calls actually return.
pub open spec fn stream(next:Next,h:History,labels:Tape,cells:Tape)->Tape decreases labels.len() {
    match active(next,h,labels) {
        Some(i) if labels.len()==cells.len()=>seq![cells[i]]+
            stream(next,h.push((labels[i],cells[i])),drop(labels,i),drop(cells,i)),
        _=>cells,
    }
}
// Recover all reserved cells from the stream, including the unused suffix after a stop.
pub open spec fn reserve(next:Next,h:History,labels:Tape,raw:Tape)->Tape decreases labels.len() {
    match active(next,h,labels) {
        Some(i) if labels.len()==raw.len()=>put(
            reserve(next,h.push((labels[i],raw[0])),drop(labels,i),raw.skip(1)),i,raw[0]),
        _=>raw,
    }
}

proof fn typed(w:nat,x:Tape,i:int,v:nat)
    requires count::valid(w,x.len(),x),v<w,0<=i<=x.len(),
    ensures count::valid(w,x.len()+1,put(x,i,v)), i<x.len() ==> count::valid(w,(x.len()-1) as nat,drop(x,i)),
{
    assert forall|j:int| 0<=j<put(x,i,v).len() implies #[trigger] put(x,i,v)[j]<w by {
        if j<i {assert(put(x,i,v)[j]==x[j]);} else if j>i {assert(put(x,i,v)[j]==x[j-1]);}
    }
    if i<x.len() {
        assert forall|j:int| 0<=j<drop(x,i).len() implies #[trigger] drop(x,i)[j]<w by {
            if j<i {assert(drop(x,i)[j]==x[j]);} else {assert(drop(x,i)[j]==x[j+1]);}
        }
    }
}

pub proof fn inverse(w:nat,next:Next,h:History,labels:Tape,t:Tape)
    requires count::valid(w,labels.len(),t),
    ensures count::valid(w,t.len(),stream(next,h,labels,t)),count::valid(w,t.len(),reserve(next,h,labels,t)),
        reserve(next,h,labels,stream(next,h,labels,t))==t,stream(next,h,labels,reserve(next,h,labels,t))==t,
    decreases labels.len(),
{
    if let Some(i)=active(next,h,labels) {
        restore(labels,i);restore(t,i);
        typed(w,t,i,t[i]);typed(w,t,0,t[0]);
        assert(drop(t,0) =~= t.skip(1));
        let rem=drop(labels,i);
        let hc=h.push((labels[i],t[i]));let hr=h.push((labels[i],t[0]));
        inverse(w,next,hc,rem,drop(t,i));
        inverse(w,next,hr,rem,t.skip(1));
        let tail=stream(next,hc,rem,drop(t,i));let cells=reserve(next,hr,rem,t.skip(1));
        undo(cells,i,t[0]);typed(w,cells,i,t[0]);
        assert(put(tail,0,t[i]) =~= seq![t[i]]+tail);
        typed(w,tail,0,t[i]);
        assert((seq![t[i]]+tail).skip(1) =~= tail);
        assert(seq![t[0]]+t.skip(1) =~= t);
    }
}

pub open spec fn observed(next:Next,h:History,labels:Tape,t:Tape,online:bool)->History decreases labels.len() {
    match active(next,h,labels) {
        Some(i) if labels.len()==t.len()=>{
            let value=if online {t[0]} else {t[i]};
            observed(next,h.push((labels[i],value)),drop(labels,i),if online {t.skip(1)}else{drop(t,i)},online)
        },
        _=>h,
    }
}

pub proof fn replay(w:nat,next:Next,h:History,labels:Tape,t:Tape)
    requires count::valid(w,labels.len(),t),
    ensures observed(next,h,labels,t,false)==observed(next,h,labels,stream(next,h,labels,t),true),
    decreases labels.len(),
{
    inverse(w,next,h,labels,t);
    if let Some(i)=active(next,h,labels) {
        typed(w,t,i,t[i]);restore(labels,i);
        let h1=h.push((labels[i],t[i]));let tail=stream(next,h1,drop(labels,i),drop(t,i));
        assert((seq![t[i]]+tail).skip(1) =~= tail);
        replay(w,next,h1,drop(labels,i),drop(t,i));
    }
}

// Full-law version for failure constructors that score even the unconsumed cells.
pub proof fn full_law(w:nat,next:Next,h:History,labels:Tape,vote:spec_fn(Tape)->bool)
    ensures count::accepts(w,labels.len(),|t:Tape|vote(reserve(next,h,labels,t)))==
        count::accepts(w,labels.len(),vote),
{
    let n=labels.len();
    let f=|t:Tape|reserve(next,h,labels,t);let g=|t:Tape|stream(next,h,labels,t);
    assert forall|t:Tape| count::valid(w,n,t) implies count::valid(w,n,#[trigger] f(t)) && count::valid(w,n,g(t))
        && g(f(t))==t && f(g(t))==t by {inverse(w,next,h,labels,t);}
    count::reindex(w,n,f,g,vote);
    assert((|t:Tape|vote(f(t))) =~= (|t:Tape|vote(reserve(next,h,labels,t))));
}

pub proof fn law(w:nat,next:Next,h:History,labels:Tape,vote:spec_fn(History)->bool)
    ensures count::accepts(w,labels.len(),|t:Tape|vote(observed(next,h,labels,t,true)))==
        count::accepts(w,labels.len(),|t:Tape|vote(observed(next,h,labels,t,false))),
{
    let n=labels.len();
    let f=|t:Tape|stream(next,h,labels,t);let g=|t:Tape|reserve(next,h,labels,t);
    let a=|t:Tape|vote(observed(next,h,labels,t,true));let b=|t:Tape|vote(observed(next,h,labels,t,false));
    assert forall|t:Tape| count::valid(w,n,t) implies count::valid(w,n,#[trigger] f(t)) && count::valid(w,n,g(t))
        && g(f(t))==t && f(g(t))==t by {inverse(w,next,h,labels,t);}
    count::reindex(w,n,f,g,a);
    let mapped=|t:Tape|a(f(t));
    assert forall|t:Tape| count::valid(w,n,t) implies #[trigger] mapped(t)==b(t) by {replay(w,next,h,labels,t);}
    count::agree(w,n,mapped,b);
}
}
