//! Counting measure on bounded fixed-length tapes, including the empty alphabet.
use vstd::prelude::*;
use vstd::set_lib::{lemma_map_size, lemma_set_disjoint_lens};

verus! {

pub type Tape = Seq<nat>;

pub open spec fn valid(w:nat, n:nat, t:Tape) -> bool {
    t.len() == n && forall|i:int| 0 <= i < t.len() ==> #[trigger] t[i] < w
}

spec fn extend(base:Set<Tape>, m:nat) -> Set<Tape> decreases m {
    if m == 0 { Set::empty() } else {
        let k = (m-1) as nat;
        extend(base,k) + base.map(|t:Tape| t.push(k))
    }
}

pub closed spec fn space(w:nat, n:nat) -> Set<Tape> decreases n {
    if n == 0 { set![Seq::empty()] } else { extend(space(w,(n-1) as nat),w) }
}

pub open spec fn accepts(w:nat, n:nat, test:spec_fn(Tape)->bool) -> nat {
    space(w,n).filter(test).len()
}

proof fn appended(base:Set<Tape>, k:nat, t:Tape)
    ensures base.map(|a:Tape|a.push(k)).contains(t) ==
        (t.len()>0 && t.last()==k && base.contains(t.drop_last())),
{
    let f = |a:Tape| a.push(k);
    base.lemma_map_contains(f,t);
    if base.map(f).contains(t) {
        let a = choose|a:Tape| base.contains(a) && t==f(a);
        assert(t.drop_last() =~= a);
    } else if t.len()>0 && t.last()==k && base.contains(t.drop_last()) {
        assert(t.drop_last().push(k) =~= t);
    }
}

proof fn extend_contains(base:Set<Tape>, m:nat, t:Tape)
    ensures extend(base,m).contains(t) ==
        (t.len()>0 && t.last()<m && base.contains(t.drop_last())),
    decreases m,
{
    if m>0 {
        let k=(m-1) as nat;
        extend_contains(base,k,t);
        appended(base,k,t);
    }
}

pub proof fn support(w:nat,n:nat,t:Tape)
    ensures space(w,n).contains(t)==valid(w,n,t),
    decreases n,
{
    if n==0 {
        if t.len()==0 { assert(t =~= Seq::empty()); }
    } else {
        let k=(n-1) as nat;
        extend_contains(space(w,k),w,t);
        if t.len()>0 {
            support(w,k,t.drop_last());
            if valid(w,n,t) {
                assert forall|i:int| 0<=i<t.drop_last().len() implies #[trigger] t.drop_last()[i]<w
                    by { assert(t.drop_last()[i]==t[i]); }
            } else if valid(w,k,t.drop_last()) && t.last()<w {
                assert forall|i:int| 0<=i<t.len() implies #[trigger] t[i]<w by {
                    if i<t.len()-1 { assert(t.drop_last()[i]==t[i]); }
                }
            }
        }
    }
}

pub open spec fn width(w:nat,n:nat) -> nat decreases n {
    if n==0 { 1 } else { width(w,(n-1) as nat)*w }
}

proof fn extend_size(base:Set<Tape>,m:nat)
    ensures extend(base,m).len()==base.len()*m,
    decreases m,
{
    if m>0 {
        let k=(m-1) as nat;
        let f=|a:Tape| a.push(k);
        extend_size(base,k);
        assert forall|a:Tape,b:Tape| base.contains(a) && base.contains(b) && #[trigger] f(a)==#[trigger] f(b)
            implies a==b by {
                assert(f(a).drop_last() =~= a);
                assert(f(b).drop_last() =~= b);
            }
        lemma_map_size(base,base.map(f),f);
        assert forall|t:Tape| extend(base,k).contains(t) implies !base.map(f).contains(t) by {
            extend_contains(base,k,t); appended(base,k,t);
        }
        assert(extend(base,k).disjoint(base.map(f)));
        lemma_set_disjoint_lens(extend(base,k),base.map(f));
        assert(extend(base,m)==extend(base,k)+base.map(f));
        assert(base.len()*m==base.len()*k+base.len()) by(nonlinear_arith)
            requires m==k+1;
        assert(extend(base,m).len()==base.len()*m);
    } else { assert(extend(base,m).len()==0); assert(base.len()*m==0) by(nonlinear_arith) requires m==0; }
}

pub proof fn population(w:nat,n:nat)
    ensures space(w,n).len()==width(w,n),
    decreases n,
{
    if n>0 { population(w,(n-1) as nat); extend_size(space(w,(n-1) as nat),w); }
}

pub proof fn agree(w:nat,n:nat,left:spec_fn(Tape)->bool,right:spec_fn(Tape)->bool)
    requires forall|t:Tape| valid(w,n,t) ==> #[trigger] left(t)==right(t),
    ensures accepts(w,n,left)==accepts(w,n,right),
{
    let s=space(w,n);
    assert(s.filter(left) =~= s.filter(right)) by {
        assert forall|t:Tape| s.filter(left).contains(t)==s.filter(right).contains(t) by {
            support(w,n,t);
        }
    }
}

pub proof fn reindex(w:nat,n:nat,f:spec_fn(Tape)->Tape,g:spec_fn(Tape)->Tape,test:spec_fn(Tape)->bool)
    requires forall|t:Tape| valid(w,n,t) ==> valid(w,n,#[trigger] f(t)) && valid(w,n,g(t))
        && g(f(t))==t && f(g(t))==t,
    ensures accepts(w,n,|t:Tape| test(f(t)))==accepts(w,n,test),
{
    let s=space(w,n);
    let a=s.filter(|t:Tape|test(f(t)));
    let b=s.filter(test);
    assert forall|x:Tape,y:Tape| a.contains(x) && a.contains(y) && #[trigger] f(x)==#[trigger] f(y)
        implies x==y by { support(w,n,x); support(w,n,y); }
    assert(a.map(f) =~= b) by {
        assert forall|y:Tape| a.map(f).contains(y)==b.contains(y) by {
            a.lemma_map_contains(f,y);
            support(w,n,y);
            if a.map(f).contains(y) {
                let x=choose|x:Tape| a.contains(x) && y==f(x);
                support(w,n,x);
            } else if b.contains(y) {
                assert(valid(w,n,f(y)));
                assert(f(g(y))==y);
                support(w,n,g(y));
                assert(a.contains(g(y)));
            }
        }
    }
    lemma_map_size(a,b,f);
}
}
