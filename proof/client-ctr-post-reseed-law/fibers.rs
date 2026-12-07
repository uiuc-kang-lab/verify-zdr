// Exact inverse images of each candidate reseed key under the first two chain queries.
use vstd::prelude::*;
use crate::{expose::*,support::b};
verus! {
pub struct Masks {pub a:u128,pub b:u128,pub c:u128}
pub open spec fn masked(m:u128,x:nat)->nat {(m^(x as u128)) as nat}
pub open spec fn key(m:Masks,y:nat,z:nat)->nat {masked(m.a,y)*b()+masked(m.b,z)}
pub open spec fn iv(m:Masks,w:nat)->nat {masked(m.c,w)}
proof fn invert(a:u128,b:u128,c:u128)
    ensures a^b==c <==> b==a^c
{assert(a^b==c <==> b==a^c) by(bit_vector);}
#[verifier::nonlinear]
pub proof fn decode_key(m:Masks,y:nat,z:nat,label:nat)
    requires y<b(),z<b(),label<b()*b(),
    ensures key(m,y,z)==label <==> y==masked(m.a,label/b()) && z==masked(m.b,label%b()),
            key(m,y,z)<b()*b()
{
    invert(m.a,y as u128,(label/b()) as u128);invert(m.b,z as u128,(label%b()) as u128);
    assert(key(m,y,z)/b()==masked(m.a,y));assert(key(m,y,z)%b()==masked(m.b,z));
}
pub open spec fn span(s:Partial)->nat {d(s)*((d(s)-1) as nat)}
pub open spec fn jcount(s:Partial)->nat {(d(s)-1) as nat}
pub open spec fn at(s:Partial,x:nat,i:nat,j:nat,m:Masks)->nat {
    let y=answer(s,x,i);let a=advance(s,x,i);key(m,y,answer(a,y,second_index(s,x,i,j)))
}
// Every label's inverse image is empty, the entire rectangle, one row, or one cell.
// Endpoints are in the row-major numbering i*(D-1)+j.
pub struct Range {pub lo:nat,pub hi:nat}
pub open spec fn empty()->Range {Range{lo:0,hi:0}}
pub open spec fn row(i:nat,j:nat)->Range {Range{lo:i*j,hi:(i+1)*j}}
pub open spec fn cell(i:nat,j:nat,l:nat)->Range {Range{lo:i*l+j,hi:i*l+j+1}}
pub open spec fn interval(s:Partial,x:nat,m:Masks,label:nat)->Range {
    let y=masked(m.a,label/b());let z=masked(m.b,label%b());let l=jcount(s);
    if known(s,x) {
        if read(s,x)!=y {empty()}
        else if known(s,y) {if read(s,y)==z {Range{lo:0,hi:span(s)}} else {empty()}}
        else if used(s,z) {empty()} else {row(index(s,z),l)}
    } else if used(s,y) {empty()} else {
        let i=index(s,y);let a=advance(s,x,i);
        if known(a,y) {if read(a,y)==z {row(i,l)} else {empty()}}
        else if used(a,z) {empty()} else {cell(i,index(a,z),l)}
    }
}
#[verifier::nonlinear]
proof fn row_math(d:nat,i:nat,j:nat,u:nat,v:nat)
    requires d>0,j<d,v<d,
    ensures (u*d<=i*d+j<(u+1)*d) <==> u==i,
            i*d+j==u*d+v <==> i==u && j==v
{}
#[verifier::nonlinear]
proof fn bounds(n:nat,l:nat,i:nat,j:nat)
    requires l>0,i<n,j<l,
    ensures i*l<=i*l+j<(i+1)*l<=n*l
{}
pub proof fn fibre(s:Partial,x:nat,m:Masks,label:nat,i:nat,j:nat)
    requires good(s),x<b(),3<=d(s),i<d(s),j<jcount(s),label<b()*b(),
    ensures ({let r=interval(s,x,m,label);let ord=i*jcount(s)+j;r.lo<=r.hi<=span(s) &&
              (at(s,x,i,j,m)==label <==> r.lo<=ord<r.hi)})
{
    let l=jcount(s);let y=masked(m.a,label/b());let z=masked(m.b,label%b());
    exposure(s,x,i);let a=advance(s,x,i);let y0=answer(s,x,i);
    let n=second_index(s,x,i,j);exposure(a,y0,n);let z0=answer(a,y0,n);
    decode_key(m,y0,z0,label);bounds(d(s),l,i,j);
    if known(s,x) {
        if y==y0 && !known(s,y) {ticket(s,y,z,i);row_math(l,i,j,index(s,z),0);
            if !used(s,z) {bounds(d(s),l,index(s,z),0);}}
    } else {
        ticket(s,x,y,i);
        if !used(s,y) {
            let u=index(s,y);let q=advance(s,x,u);exposure(s,x,u);bounds(d(s),l,u,0);
            row_math(l,i,j,u,0);
            if !known(q,y) && !used(q,z) {ticket(q,y,z,j);row_math(l,i,j,u,index(q,z));bounds(d(s),l,u,index(q,z));}
            else if !known(q,y) {ticket(q,y,z,j);}
        }
    }
}
pub open spec fn overlap(r:Range,k:nat)->nat {
    if k<=r.lo {0nat} else if k<r.hi {(k-r.lo) as nat} else {(r.hi-r.lo) as nat}
}
pub open spec fn bad(s:Partial,x:nat,m:Masks,labels:Seq<nat>,k:nat)->nat decreases labels.len() {
    if labels.len()==0 {0} else {bad(s,x,m,labels.drop_last(),k)+overlap(interval(s,x,m,labels.last()),k)}
}
pub open spec fn allowed(l:Seq<nat>)->bool {
    l.no_duplicates() && forall|i:int| 0<=i<l.len() ==> #[trigger] l[i]<b()*b()
}
pub proof fn allowed_prefix(l:Seq<nat>)
    requires allowed(l),l.len()>0,
    ensures allowed(l.drop_last()),!l.drop_last().contains(l.last())
{
    let p=l.drop_last();assert forall|i:int| 0<=i<p.len() implies #[trigger] p[i]<b()*b() by {assert(p[i]==l[i]);}
    assert forall|i:int,j:int| 0<=i<p.len() && 0<=j<p.len() && i!=j implies p[i]!=p[j] by {assert(p[i]==l[i] && p[j]==l[j]);}
    if p.contains(l.last()) {let k=choose|i:int| 0<=i<p.len() && p[i]==l.last();assert(p[k]==l[k] && l[l.len()-1]==l.last());}
}
#[verifier::nonlinear]
pub proof fn bad_increment(s:Partial,x:nat,m:Masks,labels:Seq<nat>,k:nat)
    requires good(s),x<b(),3<=d(s),k<span(s),allowed(labels),
    ensures ({let z=at(s,x,k/jcount(s),k%jcount(s),m);bad(s,x,m,labels,k+1)==bad(s,x,m,labels,k)+if labels.contains(z){1nat}else{0nat}}),
    decreases labels.len()
{
    if labels.len()>0 {
        let p=labels.drop_last();let t=labels.last();allowed_prefix(labels);
        let i=k/jcount(s);let j=k%jcount(s);let z=at(s,x,i,j,m);
        assert(i<d(s) && j<jcount(s) && k==i*jcount(s)+j);
        bad_increment(s,x,m,p,k);fibre(s,x,m,t,i,j);let r=interval(s,x,m,t);
        assert(overlap(r,k+1)==overlap(r,k)+(if z==t {1nat}else{0nat}));
        assert(p.push(t)==labels);
    }
}
pub proof fn bad_zero(s:Partial,x:nat,m:Masks,l:Seq<nat>)
    ensures bad(s,x,m,l,0)==0,decreases l.len()
{if l.len()>0 {bad_zero(s,x,m,l.drop_last());}}
pub proof fn base_case(s:Partial,x:nat,m:Masks,l:Seq<nat>,k:nat)
    requires good(s),x<b(),3<=d(s),allowed(l),k<=span(s),
    ensures bad(s,x,m,l,k)<=k,decreases k
{
    if k==0 {bad_zero(s,x,m,l);}
    else {let j=(k-1) as nat;bad_increment(s,x,m,l,j);base_case(s,x,m,l,j);}
}
// Uniformly fresh first input with no charged self-loop / old-second-hit label:
// each reserved label occupies at most one ordered pair. Under a repeated input
// the exact preimage interval remains usable without this premise.
pub open spec fn regular(s:Partial,x:nat,m:Masks,t:nat)->bool {
    let y=masked(m.a,t/b());let z=masked(m.b,t%b());
    used(s,y) || !known(advance(s,x,index(s,y)),y) || read(advance(s,x,index(s,y)),y)!=z
}
#[verifier::nonlinear]
pub proof fn useful(s:Partial,x:nat,m:Masks,l:Seq<nat>)
    requires good(s),x<b(),3<=d(s),allowed(l),!known(s,x),
        forall|i:int| 0<=i<l.len() ==> regular(s,x,m,#[trigger] l[i]),
    ensures bad(s,x,m,l,span(s))<=l.len(),decreases l.len()
{
    if l.len()>0 {
        let p=l.drop_last();allowed_prefix(l);
        assert forall|i:int| 0<=i<p.len() implies regular(s,x,m,#[trigger] p[i]) by {assert(p[i]==l[i]);}
        useful(s,x,m,p);let t=l.last();assert(regular(s,x,m,t));
    }
}
// With no previous expansion-table cells, only the self-loop E(X)=X
// can contribute a whole row for one label.
#[verifier::nonlinear]
pub proof fn empty_view(s:Partial,x:nat,m:Masks,l:Seq<nat>)
    requires good(s),s.h==0,x<b(),allowed(l),
    ensures bad(s,x,m,l,span(s))<=l.len()+(if l.contains(key(m,x,x)){(d(s)-2) as nat}else{0nat}),
    decreases l.len()
{
    if l.len()>0 {
        let p=l.drop_last();let t=l.last();allowed_prefix(l);empty_view(s,x,m,p);assert(p.push(t)==l);
        let y=masked(m.a,t/b());let z=masked(m.b,t%b());decode_key(m,y,z,t);
        ticket(s,x,y,0);let i=index(s,y);ticket(s,x,y,i);exposure(s,x,i);
        let a=advance(s,x,i);
        if known(a,y) {
            assert((a.input.inv)(y)==0 && (a.input.f)(0)==x && (a.input.f)(0)==y);
            assert(read(a,y)==y);
            if z==y {assert(t==key(m,x,x));}
        }
        if t==key(m,x,x) {assert(!p.contains(key(m,x,x)));}
    }
}
#[verifier::nonlinear]
pub proof fn covered(s:Partial,x:nat,m:Masks)
    requires good(s),x<b(),3<=d(s),known(s,x),known(s,read(s,x)),
    ensures ({let y=read(s,x);let t=key(m,y,read(s,y));
        bad(s,x,m,seq![t],span(s))==span(s)})
{
    let y=read(s,x);let z=read(s,y);let t=key(m,y,z);let l=seq![t];
    assert(y<b() && z<b());decode_key(m,y,z,0);decode_key(m,y,z,t);
    let r=interval(s,x,m,t);assert(r.lo==0 && r.hi==span(s));
    assert(overlap(r,span(s))==span(s));assert(l.len()==1 && l.last()==t && l.drop_last().len()==0);
    reveal_with_fuel(bad,2);
    assert(bad(s,x,m,l.drop_last(),span(s))==0);
    assert(bad(s,x,m,l,span(s))==overlap(r,span(s)));
}
} // verus!
