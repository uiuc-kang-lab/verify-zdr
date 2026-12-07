use vstd::prelude::*;
use crate::recoding as digits;
use crate::selected;
verus! {

// The accompanying HOL proof realizes this interface in the P-384 group
// using B(a,b) = [a]G + [b]Q. No injectivity of B is required.
#[verifier::reject_recursive_types(T)]
pub struct Group<T> {
    pub basis: spec_fn(int,int)->T,
    pub add: spec_fn(T,T)->T,
    pub invert: spec_fn(T)->T,
    pub zero: T,
    pub generator: T,
    pub public: T,
}
pub open spec fn laws<T>(o:Group<T>) -> bool {
    &&& o.zero==(o.basis)(0,0)
    &&& o.generator==(o.basis)(1,0)
    &&& o.public==(o.basis)(0,1)
    &&& forall |a:int,b:int| #[trigger] (o.invert)((o.basis)(a,b))==(o.basis)(-a,-b)
    &&& forall |a:int,b:int,c:int,d:int| #[trigger] (o.add)((o.basis)(a,b),(o.basis)(c,d))
                                             ==(o.basis)(a+c,b+d)
}
pub open spec fn odd<T>(o:Group<T>, base:T, index:nat) -> T decreases index {
    if index==0 { base } else { selected::build(o,base,odd(o,base,(index-1) as nat)) }
}
proof fn table<T>(o:Group<T>, row:nat, i:nat)
    requires laws(o),row<2
    ensures odd(o,if row==0 {o.public} else {o.generator},i)==
                 (o.basis)(if row==0 {0} else {(2*i+1) as int},if row==0 {(2*i+1) as int} else {0})
    decreases i
{
    if i>0 { table(o,row,(i-1) as nat); }
}
pub struct State<T> { pub physical:T, pub empty:bool, pub negative:bool }
pub open spec fn represents<T>(o:Group<T>, a:State<T>, g:int, q:int) -> bool {
    if a.empty { g==0 && q==0 }
    else { a.physical==(o.basis)(if a.negative {-g} else {g},if a.negative {-q} else {q}) }
}
// A successful conditional coordinate blinding keeps the represented point.
// Arithmetic at the actual blinder is qualified separately in the parent.
pub open spec fn step<T>(o:Group<T>, s:State<T>, row:nat, d:int) -> State<T> {
    let p=selected::plan(row,s.empty,s.negative,d);
    let entry=odd(o,if row==0 {o.public} else {o.generator},p.slot);
    let old=if p.flip {(o.invert)(s.physical)} else {s.physical};
    let physical=if p.load {entry} else if p.add {(o.add)(old,entry)} else {old};
    State{physical,empty:p.empty,negative:p.negative}
}
proof fn row_step<T>(o:Group<T>,s:State<T>,row:nat,d:int,g:int,q:int)
    requires laws(o),row<2,represents(o,s,g,q),
             -16<d<16, d==0 || d%2==1
    ensures represents(o,step(o,s,row,d), g+if row==1 {d} else {0}, q+if row==0 {d} else {0})
{
    let p=selected::plan(row,s.empty,s.negative,d);
    selected::classify(row,s.empty,s.negative,d);
    if d!=0 {
        let magnitude=if d<0 {-d} else {d};
        assert(magnitude%2==1);
        assert(2*p.slot+1==magnitude);
        table(o,row,p.slot);
    }
    if s.empty {} else if s.negative {} else {}
}
pub open spec fn column<T>(o:Group<T>,s:State<T>) -> State<T> {
    State {physical: if selected::double_column(s.empty) {(o.add)(s.physical,s.physical)} else {s.physical},
           empty:s.empty,negative:s.negative}
}
pub open spec fn finish<T>(o:Group<T>,s:State<T>) -> T {
    let action=selected::finish(s.empty,s.negative);
    if action==2 { o.zero } else if action==1 { (o.invert)(s.physical) } else { s.physical }
}
pub open spec fn head(s:Seq<int>) -> int { if s.len()==0 {0} else {s[0]} }
pub open spec fn tail(s:Seq<int>) -> Seq<int> { if s.len()==0 {s} else {s.drop_first()} }
pub open spec fn walk<T>(o:Group<T>,qs:Seq<int>,gs:Seq<int>,unused:T) -> State<T>
    decreases qs.len()+gs.len()
{
    if qs.len()==0 && gs.len()==0 {State{physical:unused,empty:true,negative:false}}
    else {
        let previous=column(o,walk(o,tail(qs),tail(gs),unused));
        step(o,step(o,previous,0,head(qs)),1,head(gs))
    }
}
pub open spec fn legal(s:Seq<int>) -> bool {
    forall |i:int| 0<=i<s.len() ==> -16<#[trigger] s[i]<16 && (s[i]==0 || s[i]%2==1)
}
pub proof fn suffix(s:Seq<int>)
    requires legal(s)
    ensures legal(tail(s)), digits::value(s)==head(s)+2*digits::value(tail(s)),
            -16<head(s)<16,head(s)==0 || head(s)%2==1
{
    assert forall|i:int| 0<=i<tail(s).len() implies
        -16<#[trigger] tail(s)[i]<16 && (tail(s)[i]==0 || tail(s)[i]%2==1) by {
        assert(tail(s)[i]==s[i+1]);
    }
}
pub proof fn accumulated<T>(o:Group<T>,qs:Seq<int>,gs:Seq<int>,unused:T)
    requires laws(o),legal(qs),legal(gs)
    ensures represents(o,walk(o,qs,gs,unused),digits::value(gs),digits::value(qs))
    decreases qs.len()+gs.len()
{
    if qs.len()>0 || gs.len()>0 {
        let q=digits::value(tail(qs)); let g=digits::value(tail(gs));
        suffix(qs);suffix(gs);
        accumulated(o,tail(qs),tail(gs),unused);
        let prior=walk(o,tail(qs),tail(gs),unused);
        let twice=column(o,prior);
        assert(represents(o,twice,2*g,2*q)) by {if prior.empty {} else if prior.negative {}}
        row_step(o,twice,0,head(qs),2*g,2*q);
        row_step(o,step(o,twice,0,head(qs)),1,head(gs),2*g,2*q+head(qs));
    }
}
pub open spec fn returned(s:int,n:nat,w:nat,bytes:Seq<int>,reported:nat)->bool {
    &&& 1<=w<=4 && n<=384 && 0<=s<digits::power(n)
    &&& if s==0 { bytes==seq![0int] && reported==1 }
        else {digits::follows(s,n,w,0,s%(2*digits::power(w)),bytes,reported)}
}
pub open spec fn slots_fit(bytes:Seq<int>,w:nat)->bool {
    forall |i:int| 0<=i<bytes.len() && bytes[i]!=0 ==>
        #[trigger] selected::slot(bytes[i]) < digits::power(w)/2
}
pub proof fn recoded(s:int,n:nat,w:nat,bytes:Seq<int>,len:nat)
    requires returned(s,n,w,bytes,len)
    ensures legal(bytes),slots_fit(bytes,w),1<=len<=385,len==bytes.len(),digits::value(bytes)==s
{
    digits::native_return(s,n,w,bytes,len);
    assert(digits::power(4)==16) by(compute);
    if w==1 {assert(digits::power(1)==2) by(compute);}
    if w==2 {assert(digits::power(2)==4) by(compute);}
    if w==3 {assert(digits::power(3)==8) by(compute);}
    assert forall|i:int| 0<=i<bytes.len() implies -16<#[trigger] bytes[i]<16
        && (bytes[i]==0 || bytes[i]%2==1) by {assert(digits::legal(bytes[i],digits::power(w)));}
    assert forall |i:int| 0<=i<bytes.len() && bytes[i]!=0 implies
        #[trigger] selected::slot(bytes[i]) < digits::power(w)/2 by {
        let d=bytes[i];
        assert(digits::legal(d,digits::power(w)));
        selected::classify(0,false,false,d);
        assert(selected::plan(0,false,false,d).slot==selected::slot(d));
        assert((if d<0 {-d} else {d})/2==selected::slot(d));
    }
}
pub proof fn native_point_combination<T>(o:Group<T>,unused:T,u1:int,u2:int,n1:nat,n2:nat,
                                          w1:nat,w2:nat,gs:Seq<int>,qs:Seq<int>,l1:nat,l2:nat)
    requires laws(o),returned(u1,n1,w1,gs,l1),returned(u2,n2,w2,qs,l2)
    ensures finish(o,walk(o,qs,gs,unused))==(o.basis)(u1,u2),
            1<=l1<=385, l1==gs.len(), 1<=l2<=385, l2==qs.len(), slots_fit(gs,w1), slots_fit(qs,w2)
{
    recoded(u1,n1,w1,gs,l1);recoded(u2,n2,w2,qs,l2);
    accumulated(o,qs,gs,unused);
    let s=walk(o,qs,gs,unused);
    if s.empty {} else if s.negative {}
}
// The two operands computed at 0x3cbc38 and 0x3cbc54, in caller order.
// This uses the Euclidean relations proved at the native division outputs.
pub proof fn ecdsa_point_at_affine_call<T>(o:Group<T>,unused:T,order:int,e:int,r:int,w:int,
        u1:int,u2:int,k1:int,k2:int,n1:nat,n2:nat,w1:nat,w2:nat,
        gs:Seq<int>,qs:Seq<int>,l1:nat,l2:nat)
    requires laws(o),order>0,0<=u1<order,0<=u2<order,
             e*w==k1*order+u1,r*w==k2*order+u2,
             returned(u1,n1,w1,gs,l1),returned(u2,n2,w2,qs,l2)
    ensures
        finish(o,walk(o,qs,gs,unused))==(o.basis)((e*w)%order,(r*w)%order),
        (finish(o,walk(o,qs,gs,unused))==o.zero
             <==> (o.basis)((e*w)%order,(r*w)%order)==o.zero),
        slots_fit(gs,w1),slots_fit(qs,w2)
{
    native_point_combination(o,unused,u1,u2,n1,n2,w1,w2,gs,qs,l1,l2);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(e*w,order,k1,u1);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(r*w,order,k2,u2);
}
}
