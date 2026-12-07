// Exact finite law and path likelihood. Every unused continuation of a stopped
// run retains its probability mass in the uniform tape experiment.
pub mod issuer_likelihood {
use super::*;
use public_issuer_sampler::{self as ps,Table,Band};
use issuance_coupling::{self as ic,Log};
use issuance_refinement::{self as ir,Return,VisibleEvent};
use public_context::{Claim,Issuer};
use multi_context::PublicAttempt;
use confined_boundary::finite_oracle::{Law,weight,power};
use confined_boundary::receipt_public_law::{self as public,atom};
use super::issuer_overlap::project;
use super::issuance_law as law;
verus! {

pub open spec fn alternatives<X>(n:nat,branch:spec_fn(nat)->Law<X>)->Law<X> decreases n {
    if n==0 {Seq::empty()}else{alternatives((n-1) as nat,branch)+branch((n-1) as nat)}
}
pub open spec fn prepend<X>(f:spec_fn(Seq<u8>)->X,i:nat)->spec_fn(Seq<u8>)->X {
    |tail:Seq<u8>|f(seq![i as u8]+tail)
}
// Fold the byte alternatives explicitly. Prepending i fixes the first ticket and
// leaves all n-1 later tickets independently available in that branch.
pub open spec fn forest<X>(n:nat,k:nat,observe:spec_fn(Seq<u8>)->X)->Law<X> decreases n,k {
    if n==0 {seq![(observe(Seq::empty()),1nat)]}
    else if k==0 {Seq::empty()}
    else {
        let i=(k-1) as nat;
        forest(n,i,observe)+forest((n-1) as nat,256,prepend(observe,i))
    }
}
pub open spec fn uniform<X>(n:nat,observe:spec_fn(Seq<u8>)->X)->Law<X> {
    forest(n,256,observe)
}
proof fn expand<X>(n:nat,k:nat,f:spec_fn(Seq<u8>)->X,branch:spec_fn(nat)->Law<X>)
    requires n>0, forall|i:nat| i<k ==> #[trigger] branch(i)==uniform((n-1) as nat,prepend(f,i)),
    ensures forest(n,k,f)==alternatives(k,branch), decreases k,
{
    if k>0 {
        let i=(k-1) as nat; expand(n,i,f,branch);
        assert(branch(i)==uniform((n-1) as nat,prepend(f,i)));
    }
}
pub open spec fn distribution(t:Table,h:Log,n:nat)->Law<Log> {
    uniform(n,|tape:Seq<u8>|ps::run(t,h,tape))
}

proof fn one<X>(a:X,b:X)
    ensures weight(seq![(a,1nat)])==1,atom(seq![(a,1nat)],b)==(if a==b {1nat}else{0nat}),
{
    reveal_with_fuel(weight,2);reveal_with_fuel(confined_boundary::finite_oracle::expectation,2);
    let ls:Law<X>=seq![(a,1nat)];
    assert(ls.len()==1 && ls.drop_last().len()==0);
    assert(ls.drop_last() =~= Seq::empty());
    assert(ls.last()==(a,1nat));
    let f=confined_boundary::finite_oracle::atom(b);
    assert(confined_boundary::finite_oracle::expectation(ls,f)==f(a));
}

proof fn append_weight<X>(a:Law<X>,b:Law<X>)
    ensures weight(a+b)==weight(a)+weight(b),decreases b.len(),
{
    if b.len()==0 {assert(a+b =~= a);}else{
        assert((a+b).drop_last() =~= a+b.drop_last());append_weight(a,b.drop_last());
    }
}
proof fn append_atom<X>(a:Law<X>,b:Law<X>,x:X)
    ensures atom(a+b,x)==atom(a,x)+atom(b,x),decreases b.len(),
{
    if b.len()==0 {assert(a+b =~= a);}else{
        assert((a+b).drop_last() =~= a+b.drop_last());append_atom(a,b.drop_last(),x);
    }
}
proof fn total<X>(n:nat,branch:spec_fn(nat)->Law<X>,unit:nat)
    requires forall|i:nat|i<n ==> weight(#[trigger] branch(i))==unit,
    ensures weight(alternatives(n,branch))==n*unit,decreases n,
{
    if n>0 {
        let j=(n-1) as nat;total(j,branch,unit);
        append_weight(alternatives(j,branch),branch(j));
        assert(weight(branch(j))==unit);
        assert(alternatives(n,branch)==alternatives(j,branch)+branch(j));
        assert(weight(alternatives(n,branch))==j*unit+unit);
        assert(n*unit==j*unit+unit) by(nonlinear_arith) requires j+1==n;
    }else{
        assert(alternatives(n,branch).len()==0);
        assert(weight(alternatives(n,branch))==0);
    }
}
pub proof fn population<X>(n:nat,f:spec_fn(Seq<u8>)->X)
    ensures weight(uniform(n,f))==power(256,n),decreases n,
{
    if n==0 {one(f(Seq::empty()),f(Seq::empty()));}
    else {
        let j=(n-1) as nat;
        let branches=|i:nat|uniform(j,prepend(f,i));
        assert forall|i:nat|i<256 implies weight(#[trigger] branches(i))==power(256,j)
            by {population(j,prepend(f,i));}
        total(256,branches,power(256,j));
        expand(n,256,f,branches);
        assert(uniform(n,f)==alternatives(256,branches));
        assert(power(256,n)==256*power(256,j));
    }
}

pub open spec fn prefix(h:Log,w:Log)->bool {h.len()<=w.len() && w.take(h.len() as int)==h}
proof fn child(h:Log,b:(Claim,Return),w:Log)
    ensures prefix(h.push(b),w)==(prefix(h,w) && h.len()<w.len() && w[h.len() as int]==b),
{
    if h.len()<w.len() {
        let n=h.len() as int;
        assert(w.take(n+1) =~= w.take(n).push(w[n]));
        assert(w.take(n+1).drop_last() =~= w.take(n));
        assert(h.push(b).drop_last() =~= h);
        assert(w.take(n+1).last()==w[n] && h.push(b).last()==b);
        if prefix(h,w) && w[n]==b {assert(w.take(n+1) =~= h.push(b));}
    }
}
pub open spec fn likelihood(t:Table,h:Log,w:Log,n:nat)->nat decreases n {
    if !prefix(h,w) {0} else if n==0 || t.policy(h).is_none() {
        if h==w {power(256,n)} else {0}
    } else {
        let c=t.policy(h).unwrap();
        if h.len()>=w.len() || w[h.len() as int].0!=c {0}
        else {
            let r=w[h.len() as int].1;
            ps::mass(t.bands(h,c),r,256)*likelihood(t,h.push((c,r)),w,(n-1) as nat)
        }
    }
}
proof fn count_bands(bs:Seq<Band>,r:Return,unit:nat,branch:spec_fn(nat)->Law<Log>,w:Log,n:nat)
    requires forall|i:nat|i<n ==> atom(#[trigger] branch(i),w)==(if ps::pick(bs,i)==r {unit}else{0nat}),
    ensures atom(alternatives(n,branch),w)==ps::mass(bs,r,n)*unit,decreases n,
{
    if n==0 {ps::empty_mass(bs,r);}else{
        let j=(n-1) as nat;
        count_bands(bs,r,unit,branch,w,j);append_atom(alternatives(j,branch),branch(j),w);
        ps::extra_ticket(bs,r,j);
        if ps::pick(bs,j)==r {
            assert((ps::mass(bs,r,j)+1)*unit==ps::mass(bs,r,j)*unit+unit) by(nonlinear_arith);
        }
    }
}
proof fn constant_branches(branch:spec_fn(nat)->Law<Log>,w:Log,unit:nat,n:nat)
    requires forall|i:nat|i<n ==> atom(#[trigger] branch(i),w)==unit,
    ensures atom(alternatives(n,branch),w)==n*unit,decreases n,
{
    if n>0 {
        let j=(n-1) as nat;
        constant_branches(branch,w,unit,j);append_atom(alternatives(j,branch),branch(j),w);
        assert(atom(branch(j),w)==unit);
        assert(atom(alternatives(n,branch),w)==j*unit+unit);
        assert(n*unit==j*unit+unit) by(nonlinear_arith) requires j+1==n;
    }else{
        assert(alternatives(n,branch).len()==0);
        assert(atom(alternatives(n,branch),w)==0);
    }
}
pub open spec fn transition(t:Table,h:Log,j:u8)->Log {
    match t.policy(h) {None=>h,Some(c)=>h.push((c,ps::pick(t.bands(h,c),j as nat)))}
}
proof fn first(t:Table,h:Log,j:u8,tail:Seq<u8>)
    ensures ps::run(t,h,seq![j]+tail)==ps::run(t,transition(t,h,j),tail),
{
    assert((seq![j]+tail).skip(1) =~= tail);
}
pub proof fn probability(t:Table,h:Log,w:Log,n:nat)
    ensures atom(distribution(t,h,n),w)==likelihood(t,h,w,n),decreases n,
{
    if n==0 {
        assert(prefix(h,h)) by {assert(h.take(h.len() as int) =~= h);}
        assert(distribution(t,h,n) =~= seq![(h,1nat)]);
        one(h,w);
        return;
    }
    let prev=(n-1) as nat;
    let observe=|tape:Seq<u8>|ps::run(t,h,tape);
    let branch=|i:nat|uniform(prev,prepend(observe,i));
    expand(n,256,observe,branch);
    assert(distribution(t,h,n)==alternatives(256,branch));
    assert forall|i:nat|i<256 implies atom(#[trigger] branch(i),w)==likelihood(t,transition(t,h,i as u8),w,prev) by {
        let next=transition(t,h,i as u8);
        assert forall|tail:Seq<u8>|observe(#[trigger] (seq![i as u8]+tail))==ps::run(t,next,tail)
            by {first(t,h,i as u8,tail);}
        assert(prepend(observe,i) =~= (|tail:Seq<u8>|ps::run(t,next,tail)));
        probability(t,next,w,prev);
    }
    match t.policy(h) {
        None=>{
            let unit=likelihood(t,h,w,prev);
            constant_branches(branch,w,unit,256);
            assert(power(256,n)==256*power(256,prev));
            if h==w {assert(prefix(h,w)) by {assert(w.take(h.len() as int) =~= h);}}
            assert(likelihood(t,h,w,n)==256*unit);
        },
        Some(c)=>{
            let eligible=prefix(h,w) && h.len()<w.len() && w[h.len() as int].0==c;
            let r=if eligible {w[h.len() as int].1}else{Return::Missing};
            let unit=if eligible {likelihood(t,h.push((c,r)),w,prev)}else{0nat};
            let bands=t.bands(h,c);
            assert forall|i:nat|i<256 implies atom(#[trigger] branch(i),w)==(if ps::pick(bands,i)==r {unit}else{0nat}) by {
                assert(i as u8 as nat==i);
                let actual=ps::pick(bands,i);child(h,(c,actual),w);
                assert(atom(branch(i),w)==likelihood(t,h.push((c,actual)),w,prev));
            }
            count_bands(bands,r,unit,branch,w,256);
            assert(likelihood(t,h,w,n)==ps::mass(bands,r,256)*unit);
        }
    }
}

} // verus!
}
