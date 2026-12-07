//! Equal-weight comparison of two finite lists of actual return tickets.
//! Ticket values retain each arm's continuation state. Only the comparison
//! uses both lists. The key can be the complete public and private return.
use crate::adaptive_law::sum;
use vstd::prelude::*;

verus! {

/// Scan from the end, with deterministic tie breaking on repeated keys.
spec fn locate<R,X>(right:Seq<R>,key:spec_fn(R)->X,x:X)->Option<int>
    decreases right.len(),
{
    if right.len()==0 { None }
    else if key(right.last())==x { Some(right.len()-1) }
    else {locate(right.drop_last(),key,x)}
}

spec fn common<L,R,X>(left:Seq<L>,right:Seq<R>,lk:spec_fn(L)->X,rk:spec_fn(R)->X)
    ->Option<(int,int)>
    decreases left.len(),
{
    if left.len()==0 {None} else {
        match locate(right,rk,lk(left.last())) {
            Some(j)=>Some((left.len()-1,j)),
            None=>common(left.drop_last(),right,lk,rk),
        }
    }
}

spec fn without<T>(s:Seq<T>,i:int)->Seq<T> {
    s.take(i)+s.skip(i+1)
}

spec fn select<L,R,X>(l:Seq<L>,r:Seq<R>,lk:spec_fn(L)->X,rk:spec_fn(R)->X)->(int,int) {
    match common(l,r,lk,rk) {
        Some(pair)=>pair,
        None=>(l.len()-1,r.len()-1),
    }
}

/// Reserve an equal key while one exists. Once the two supports are disjoint,
/// the remaining tickets pair in list order with their full continuations.
pub closed spec fn by_key<L,R,X>(l:Seq<L>,r:Seq<R>,lk:spec_fn(L)->X,rk:spec_fn(R)->X)
    ->Seq<(L,R)>
    decreases l.len(),
{
    if l.len()==0 || r.len()==0 {Seq::empty()} else {
        let (i,j)=select(l,r,lk,rk);
        if 0<=i<l.len() && 0<=j<r.len() {
            by_key(without(l,i),without(r,j),lk,rk).push((l[i],r[j]))
        } else {Seq::empty()}
    }
}

pub open spec fn rows<X>(l:Seq<X>,r:Seq<X>)->Seq<(X,X)> {
    by_key(l,r,|x:X|x,|x:X|x)
}

proof fn locate_sound<R,X>(r:Seq<R>,rk:spec_fn(R)->X,x:X)
    ensures match locate(r,rk,x) {
        Some(j)=>0<=j<r.len() && rk(r[j])==x,
        None=>forall|j:int|0<=j<r.len() ==> rk(#[trigger] r[j])!=x,
    },
    decreases r.len(),
{
    if r.len()>0 {
        assert(r.last()==r[r.len()-1]);
        if rk(r.last())!=x {
            let p=r.drop_last();
            locate_sound(p,rk,x);
            if locate(p,rk,x).is_none() {
                assert forall|j:int|0<=j<r.len() implies rk(#[trigger] r[j])!=x by {
                    if j<p.len() {assert(r[j]==p[j]);}
                }
            } else {
                let j=locate(p,rk,x).unwrap();
                assert(r[j]==p[j]);
            }
        }
    }
}

spec fn disjoint<L,R,X>(l:Seq<L>,r:Seq<R>,lk:spec_fn(L)->X,rk:spec_fn(R)->X)->bool {
    forall|i:int,j:int| 0<=i<l.len() && 0<=j<r.len() ==>
        lk(#[trigger] l[i])!=rk(#[trigger] r[j])
}

proof fn common_sound<L,R,X>(l:Seq<L>,r:Seq<R>,lk:spec_fn(L)->X,rk:spec_fn(R)->X)
    ensures match common(l,r,lk,rk) {
        Some((i,j))=>0<=i<l.len() && 0<=j<r.len() && lk(l[i])==rk(r[j]),
        None=>disjoint(l,r,lk,rk),
    },
    decreases l.len(),
{
    if l.len()>0 {
        let p=l.drop_last();
        assert(l.last()==l[l.len()-1]);
        locate_sound(r,rk,lk(l.last()));
        if locate(r,rk,lk(l.last())).is_none() {
            common_sound(p,r,lk,rk);
            if common(p,r,lk,rk).is_none() {
                assert forall|i:int,j:int| 0<=i<l.len() && 0<=j<r.len() implies
                    lk(#[trigger] l[i])!=rk(#[trigger] r[j]) by {
                    if i<p.len() {assert(p[i]==l[i]);}
                }
            } else {
                let (i,j)=common(p,r,lk,rk).unwrap();
                assert(p[i]==l[i]);
            }
        }
    }
}

proof fn removed<T>(s:Seq<T>,i:int,f:spec_fn(T)->nat)
    requires 0<=i<s.len(),
    ensures sum(s,f)==sum(without(s,i),f)+f(s[i]),
    decreases s.len(),
{
    let p=s.drop_last();
    let rest=without(s,i);
    assert(s.last()==s[s.len()-1]);
    if i==s.len()-1 {
        assert(rest =~= p);
    } else {
        removed(p,i,f);
        assert(rest.drop_last() =~= without(p,i));
        assert(rest.last()==rest[rest.len()-1]);
        assert(rest.last()==s.last());
        assert(p[i]==s[i]);
    }
}

pub proof fn by_key_marginals<L,R,X>(l:Seq<L>,r:Seq<R>,lk:spec_fn(L)->X,rk:spec_fn(R)->X,
    f:spec_fn(L)->nat,g:spec_fn(R)->nat)
    requires l.len()==r.len(),
    ensures ({
        let ps=by_key(l,r,lk,rk);
        &&& ps.len()==l.len()
        &&& sum(ps,|p:(L,R)|f(p.0))==sum(l,f)
        &&& sum(ps,|p:(L,R)|g(p.1))==sum(r,g)
    }),
    decreases l.len(),
{
    if l.len()>0 {
        common_sound(l,r,lk,rk);
        let (i,j)=select(l,r,lk,rk);
        let ll=without(l,i);let rr=without(r,j);
        removed(l,i,f);removed(r,j,g);
        by_key_marginals(ll,rr,lk,rk,f,g);
        let ps=by_key(l,r,lk,rk);
        assert(ps.drop_last() =~= by_key(ll,rr,lk,rk));
        assert(ps.last()==(l[i],r[j]));
    }
}

pub proof fn marginals<X>(l:Seq<X>,r:Seq<X>,f:spec_fn(X)->nat)
    requires l.len()==r.len(),
    ensures rows(l,r).len()==l.len(),
        sum(rows(l,r),|p:(X,X)|f(p.0))==sum(l,f),
        sum(rows(l,r),|p:(X,X)|f(p.1))==sum(r,f),
{
    by_key_marginals(l,r,|x:X|x,|x:X|x,f,f);
}

pub open spec fn count<L,X>(s:Seq<L>,key:spec_fn(L)->X,x:X)->nat {
    sum(s,|v:L|if key(v)==x {1nat} else {0nat})
}

pub open spec fn matches<L,R,X>(ps:Seq<(L,R)>,lk:spec_fn(L)->X,rk:spec_fn(R)->X,x:X)->nat {
    sum(ps,|p:(L,R)|if lk(p.0)==x && rk(p.1)==x {1nat} else {0nat})
}

proof fn absence<L,X>(s:Seq<L>,key:spec_fn(L)->X,x:X)
    requires forall|i:int|0<=i<s.len() ==> key(#[trigger] s[i])!=x,
    ensures count(s,key,x)==0,
    decreases s.len(),
{
    if s.len()>0 {
        let p=s.drop_last();
        assert forall|i:int|0<=i<p.len() implies key(#[trigger] p[i])!=x by {
            assert(s[i]==p[i]);
        }
        absence(p,key,x);
        assert(s.last()==s[s.len()-1]);
    }
}

/// Per-key matched mass attains the full smaller histogram, even when the
/// two arms list distinct underlying tickets or duplicate observations.
pub proof fn maximal<L,R,X>(l:Seq<L>,r:Seq<R>,lk:spec_fn(L)->X,rk:spec_fn(R)->X,x:X)
    requires l.len()==r.len(),
    ensures matches(by_key(l,r,lk,rk),lk,rk,x)==
        if count(l,lk,x)<=count(r,rk,x) {count(l,lk,x)} else {count(r,rk,x)},
    decreases l.len(),
{
    if l.len()>0 {
        common_sound(l,r,lk,rk);
        let (i,j)=select(l,r,lk,rk);
        let ll=without(l,i);let rr=without(r,j);
        let fl=|v:L|if lk(v)==x {1nat} else {0nat};
        let fr=|v:R|if rk(v)==x {1nat} else {0nat};
        removed(l,i,fl); removed(r,j,fr);
        maximal(ll,rr,lk,rk,x);
        let ps=by_key(l,r,lk,rk);
        assert(ps.drop_last() =~= by_key(ll,rr,lk,rk));
        assert(ps.last()==(l[i],r[j]));
        if common(l,r,lk,rk).is_none() {
            if exists|a:int|0<=a<l.len() && lk(#[trigger] l[a])==x {
                let a=choose|a:int|0<=a<l.len() && lk(#[trigger] l[a])==x;
                assert forall|b:int|0<=b<r.len() implies rk(#[trigger] r[b])!=x by {
                    assert(lk(l[a])!=rk(r[b]));
                }
                absence(r,rk,x);
            } else {absence(l,lk,x);}
        }
    }
}

}
