// Uniform permutation exposure for the six actual counter inputs of one key.
use vstd::prelude::*;
use crate::support::{self,b,decode,total,Triple};
verus! {
pub struct Perm {pub f:spec_fn(nat)->nat, pub inv:spec_fn(nat)->nat}
pub open spec fn valid(p:Perm) -> bool {
    (forall|x:nat| x<b() ==> (#[trigger] (p.f)(x))<b() && (p.inv)((p.f)(x))==x) &&
    (forall|x:nat| x<b() ==> (#[trigger] (p.inv)(x))<b() && (p.f)((p.inv)(x))==x)
}
pub open spec fn id() -> Perm {Perm{f:|i:nat|i,inv:|i:nat|i}}
pub open spec fn swap(x:nat,a:nat,c:nat) -> nat {if x==a {c} else if x==c {a} else {x}}
pub open spec fn switch(p:Perm,a:nat,c:nat) -> Perm {
    Perm{f:|i:nat|(p.f)(swap(i,a,c)),inv:|v:nat|swap((p.inv)(v),a,c)}
}
pub proof fn switched(p:Perm,a:nat,c:nat)
    requires valid(p),a<b(),c<b(),
    ensures valid(switch(p,a,c))
{
    let s=switch(p,a,c);
    assert forall|x:nat| x<b() implies (#[trigger] (s.f)(x))<b() && (s.inv)((s.f)(x))==x by {
        assert(swap(x,a,c)<b()); assert((p.inv)((p.f)(swap(x,a,c)))==swap(x,a,c));
        assert((p.f)((p.inv)(x))==x);
    }
    assert forall|x:nat| x<b() implies (#[trigger] (s.inv)(x))<b() && (s.f)((s.inv)(x))==x by { assert((p.f)((p.inv)(x))==x); }
}
pub open spec fn place(p:Perm,i:nat,w:nat) -> Perm {switch(p,i,(p.inv)(w))}
pub proof fn placed(p:Perm,i:nat,w:nat)
    requires valid(p),i<b(),w<b(),
    ensures valid(place(p,i,w)), (place(p,i,w).f)(i)==w,
        forall|j:nat| j<b() && j!=i && (p.f)(j)!=w ==> #[trigger] (place(p,i,w).f)(j)==(p.f)(j)
{
    switched(p,i,(p.inv)(w));
    assert forall|j:nat| j<b() && j!=i && (p.f)(j)!=w implies #[trigger] (place(p,i,w).f)(j)==(p.f)(j) by {
        assert((p.f)((p.inv)(w))==w);
    }
}
pub closed spec fn first(z:nat) -> Perm {
    let t=decode(z);place(place(place(id(),0,t.a),1,t.b),2,t.c)
}
pub proof fn first_three(z:nat)
    requires z<total(),
    ensures valid(first(z)),(first(z).f)(0)==decode(z).a,(first(z).f)(1)==decode(z).b,(first(z).f)(2)==decode(z).c
{
    support::decode_ticket(z);let t=decode(z);let p=id();assert(valid(p));
    placed(p,0,t.a);let a=place(p,0,t.a);placed(a,1,t.b);
    let ab=place(a,1,t.b);placed(ab,2,t.c);
}
pub open spec fn choices() -> nat {((b()-3) as nat)*((b()-4) as nat)}
pub open spec fn tails() -> nat {(b()-5) as nat}
pub struct Ticket {pub z:nat,pub q:nat,pub r:nat}
pub open spec fn legal(t:Ticket) -> bool {t.z<total() && t.q<choices() && t.r<tails()}
pub open spec fn pos4(q:nat) -> nat {3+q/((b()-4) as nat)}
pub open spec fn pos5(q:nat) -> nat {4+q%((b()-4) as nat)}
pub closed spec fn after_pair(z:nat,q:nat) -> Perm {
    let p=first(z);switch(switch(p,3,pos4(q)),4,pos5(q))
}
pub closed spec fn next_key(z:nat,q:nat) -> nat {
    let p=after_pair(z,q);(p.f)(3)*b()+(p.f)(4)
}
pub closed spec fn six(t:Ticket) -> Perm {
    switch(after_pair(t.z,t.q),5,5+t.r)
}
pub open spec fn next_v(t:Ticket) -> nat {(six(t).f)(5)}
#[verifier::nonlinear]
pub proof fn pair_layout(z:nat,q:nat)
    requires z<total(),q<choices(),
    ensures valid(after_pair(z,q)), next_key(z,q)<b()*b(),
        next_key(z,q)==(after_pair(z,q).f)(3)*b()+(after_pair(z,q).f)(4),
        forall|i:nat| i<3 ==> #[trigger] (after_pair(z,q).f)(i)==(first(z).f)(i)
{
    first_three(z);let p=first(z);let a=pos4(q);let c=pos5(q);
    assert(3<=a<b() && 4<=c<b());switched(p,3,a);switched(switch(p,3,a),4,c);
}
#[verifier::nonlinear]
pub proof fn pair_unique(z:nat,q:nat,q2:nat)
    requires z<total(),q<choices(),q2<choices(),next_key(z,q)==next_key(z,q2),
    ensures q==q2
{
    pair_layout(z,q);pair_layout(z,q2);let p=first(z);
    let a=pos4(q);let a2=pos4(q2);let c=pos5(q);let c2=pos5(q2);
    let u=after_pair(z,q);let u2=after_pair(z,q2);
    assert((u.f)(3)==(u2.f)(3) && (u.f)(4)==(u2.f)(4));
    first_three(z);
    assert((p.f)(a)==(p.f)(a2));assert((p.inv)((p.f)(a))==a && (p.inv)((p.f)(a2))==a2);
    let s=switch(p,3,a);switched(p,3,a);
    assert((s.f)(c)==(s.f)(c2));assert((s.inv)((s.f)(c))==c && (s.inv)((s.f)(c2))==c2);
}
pub proof fn layout(t:Ticket)
    requires legal(t),
    ensures valid(six(t)),(six(t).f)(0)==decode(t.z).a,(six(t).f)(1)==decode(t.z).b,
        (six(t).f)(2)==decode(t.z).c,next_key(t.z,t.q)==(six(t).f)(3)*b()+(six(t).f)(4),
        next_v(t)<b()
{
    first_three(t.z);pair_layout(t.z,t.q);switched(after_pair(t.z,t.q),5,5+t.r);
}
pub open spec fn fixes_tail(p:Perm) -> bool {valid(p) && forall|i:nat| i<6 ==> #[trigger] (p.f)(i)==i}
pub open spec fn compose(p:Perm,q:Perm) -> Perm {
    Perm{f:|i:nat|(p.f)((q.f)(i)),inv:|v:nat|(q.inv)((p.inv)(v))}
}
pub proof fn composed(p:Perm,q:Perm)
    requires valid(p),valid(q),ensures valid(compose(p,q))
{
    let s=compose(p,q);
    assert forall|x:nat| x<b() implies (#[trigger] (s.f)(x))<b() && (s.inv)((s.f)(x))==x by {
        assert((q.inv)((q.f)(x))==x && (p.inv)((p.f)((q.f)(x)))==(q.f)(x));
        }
    assert forall|x:nat| x<b() implies (#[trigger] (s.inv)(x))<b() && (s.f)((s.inv)(x))==x by { assert((p.f)((p.inv)(x))==x && (q.f)((q.inv)((p.inv)(x)))==(p.inv)(x)); }
}
// Every full completion of the exposed six values corresponds bijectively to
// a permutation fixing positions 0..5. Thus every ticket has the same number
// of full completions, independent of the key and incoming counter.
pub open spec fn residual(p:Perm,f:Perm) -> Perm {
    compose(Perm{f:p.inv,inv:p.f},f)
}
pub proof fn completion_bijection(t:Ticket,f:Perm,tail:Perm)
    requires legal(t),valid(f),fixes_tail(tail),
        forall|i:nat| i<6 ==> #[trigger] (f.f)(i)==(six(t).f)(i),
    ensures fixes_tail(residual(six(t),f)),valid(compose(six(t),tail)),
        forall|i:nat| i<b() ==> #[trigger] (compose(six(t),residual(six(t),f)).f)(i)==(f.f)(i),
        forall|i:nat| i<b() ==> #[trigger] (residual(six(t),compose(six(t),tail)).f)(i)==(tail.f)(i),
        forall|i:nat| i<6 ==> #[trigger] (compose(six(t),tail).f)(i)==(six(t).f)(i)
{
    layout(t);let p=six(t);let reverse=Perm{f:p.inv,inv:p.f};assert(valid(reverse));
    composed(reverse,f);composed(p,tail);
}
// Invert the three remaining position choices for any full permutation.
proof fn unused(p:Perm,f:Perm,n:nat)
    requires valid(p),valid(f),n<b(),forall|i:nat| i<n ==> #[trigger] (p.f)(i)==(f.f)(i),
    ensures n<=(p.inv)((f.f)(n))<b()
{
    let j=(p.inv)((f.f)(n));
    if j<n {assert((p.f)(j)==(f.f)(j));assert((f.inv)((f.f)(n))==n && (f.inv)((f.f)(j))==j);}
}
#[verifier::nonlinear]
proof fn recover_pair(a:nat,c:nat)
    requires 3<=a<b(),4<=c<b(),
    ensures ({let q=((a-3) as nat)*((b()-4) as nat)+((c-4) as nat);q<choices() && pos4(q)==a && pos5(q)==c})
{}
pub proof fn all_tables(f:Perm)
    requires valid(f),
    ensures exists|t:Ticket| legal(t) && forall|i:nat| i<6 ==> #[trigger] (six(t).f)(i)==(f.f)(i)
{
    let x=Triple{a:(f.f)(0),b:(f.f)(1),c:(f.f)(2)};
    assert((f.inv)(x.a)==0 && (f.inv)(x.b)==1 && (f.inv)(x.c)==2);
    support::encode_ticket(x);let z=support::rank(x);first_three(z);
    let p=first(z);assert forall|i:nat| i<3 implies #[trigger] (p.f)(i)==(f.f)(i) by {assert(i==0 || i==1 || i==2);}
    unused(p,f,3);let a=(p.inv)((f.f)(3));let p4=switch(p,3,a);switched(p,3,a);
    assert forall|i:nat| i<4 implies #[trigger] (p4.f)(i)==(f.f)(i) by {if i<3 {assert((p.f)(i)==(f.f)(i));}}
    unused(p4,f,4);let c=(p4.inv)((f.f)(4));recover_pair(a,c);
    let q=((a-3) as nat)*((b()-4) as nat)+((c-4) as nat);
    let p5=after_pair(z,q);switched(p4,4,c);
    assert forall|i:nat| i<5 implies #[trigger] (p5.f)(i)==(f.f)(i) by {if i<4 {assert((p4.f)(i)==(f.f)(i));}}
    unused(p5,f,5);let d=(p5.inv)((f.f)(5));let t=Ticket{z,q,r:(d-5) as nat};
    assert(legal(t));
    assert forall|i:nat| i<6 implies #[trigger] (six(t).f)(i)==(f.f)(i) by {if i<5 {assert((p5.f)(i)==(f.f)(i));}}
}
pub proof fn unique_table_tickets(t:Ticket,u:Ticket)
    requires legal(t),legal(u),forall|i:nat| i<6 ==> #[trigger] (six(t).f)(i)==(six(u).f)(i),
    ensures t==u
{
    layout(t);layout(u);support::decode_ticket(t.z);support::decode_ticket(u.z);
    assert(decode(t.z)==decode(u.z));pair_unique(t.z,t.q,u.q);let p=after_pair(t.z,t.q);
    pair_layout(t.z,t.q);assert((p.f)(5+t.r)==(p.f)(5+u.r));
    assert((p.inv)((p.f)(5+t.r))==5+t.r && (p.inv)((p.f)(5+u.r))==5+u.r);
}
// Input i of this table denotes the native big-endian counter V+i+1 mod B.
// A retained old key consequently uses its installed table at the new IV.
pub open spec fn relative(v:nat,arg:nat) -> nat {((arg+b()-v-1) as nat)%b()}
pub proof fn rebased(v:nat,i:nat)
    requires v<b(),i<b(),
    ensures relative(v,support::ctr(v,i+1))==i,
            support::ctr(v,relative(v,i)+1)==i
{}
} // verus!
