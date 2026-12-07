// The three big-endian 128-bit blocks of one successful native AES-256 draw.
use vstd::prelude::*;
use crate::history::{self,Draw,Outcome};
use crate::law;
verus! {
pub open spec fn b() -> nat { 0x100000000000000000000000000000000nat }
pub closed spec fn total() -> nat { b()*((b()-1) as nat)*((b()-2) as nat) }
pub closed spec fn over() -> nat { 0xfffffffffffffffeffffffffnat }
pub open spec fn low() -> nat { (history::prime()%b()) as nat }
pub closed spec fn accepted() -> nat { (total()-over()) as nat }

#[verifier::nonlinear]
pub proof fn constants()
    ensures law::alphabet()==b()*b()*b(),
            history::prime()==(b()-1)*b()*b()+(b()-2)*b()+low(),
            0<low()<b()-2, over()==b()-2-low(), 0<over()<total(),1<accepted(),
            total()-accepted()==over(),
            over()==0x1000000000000000000000000nat-0x100000000nat-1
{
}

pub struct Triple {pub a:nat,pub b:nat,pub c:nat}
pub open spec fn good(t:Triple) -> bool {
    t.a<b() && t.b<b() && t.c<b() && t.a!=t.b && t.a!=t.c && t.b!=t.c
}
pub closed spec fn value(t:Triple) -> nat { (t.a*b()+t.b)*b()+t.c }
pub closed spec fn digits(v:nat) -> Triple {
    Triple{a:(v/b())/b(),b:(v/b())%b(),c:v%b()}
}
pub closed spec fn supported(v:nat) -> bool { v<law::alphabet() && good(digits(v)) }

pub open spec fn skip(n:nat, omit:nat) -> nat { if n<omit {n} else {n+1} }
pub open spec fn unskip(x:nat, omit:nat) -> nat { if x<omit {x} else {(x-1) as nat} }
pub proof fn skip_inverse(n:nat,omit:nat)
    ensures skip(n,omit)!=omit, unskip(skip(n,omit),omit)==n,
            n!=omit ==> skip(unskip(n,omit),omit)==n
{}

pub open spec fn smaller(a:nat,b:nat) -> nat {if a<b {a} else {b}}
pub open spec fn larger(a:nat,b:nat) -> nat {if a<b {b} else {a}}
pub closed spec fn decode(z:nat) -> Triple {
    let outer=z/((b()-2) as nat);
    let a=outer/((b()-1) as nat);
    let middle=skip(outer%((b()-1) as nat),a);
    let c=skip(skip(z%((b()-2) as nat),(larger(a,middle)-1) as nat),smaller(a,middle));
    Triple{a:a,b:middle,c:c}
}
pub closed spec fn rank(t:Triple) -> nat {
    let outer=t.a*((b()-1) as nat)+unskip(t.b,t.a);
    let inner=unskip(unskip(t.c,smaller(t.a,t.b)),(larger(t.a,t.b)-1) as nat);
    outer*((b()-2) as nat)+inner
}
#[verifier::nonlinear]
pub proof fn decode_ticket(z:nat)
    requires z<total(),
    ensures good(decode(z)), rank(decode(z))==z
{
    let outer=z/((b()-2) as nat); let a=outer/((b()-1) as nat);
    let j=outer%((b()-1) as nat);let k=z%((b()-2) as nat);let middle=skip(j,a);
    skip_inverse(j,a);
    let l=smaller(a,middle);let h=larger(a,middle);
    skip_inverse(k,(h-1) as nat);skip_inverse(skip(k,(h-1) as nat),l);
}
#[verifier::nonlinear]
pub proof fn encode_ticket(t:Triple)
    requires good(t),
    ensures rank(t)<total(), decode(rank(t))==t, digits(value(t))==t,
            0<value(t)<law::alphabet()
{
    let j=unskip(t.b,t.a);let l=smaller(t.a,t.b);let h=larger(t.a,t.b);
    let k=unskip(unskip(t.c,l),(h-1) as nat);
    skip_inverse(t.b,t.a);skip_inverse(t.c,l);skip_inverse(unskip(t.c,l),(h-1) as nat);
    assert(j<b()-1 && k<b()-2);
    let outer=t.a*((b()-1) as nat)+j;
    assert(rank(t)/((b()-2) as nat)==outer);
    assert(rank(t)%((b()-2) as nat)==k);
    assert(outer/((b()-1) as nat)==t.a);
    assert(outer%((b()-1) as nat)==j);
}
#[verifier::nonlinear]
pub proof fn unrank_magnitude(v:nat)
    requires v<law::alphabet(),
    ensures value(digits(v))==v
{}
#[verifier::nonlinear]
pub proof fn threshold(t:Triple)
    requires good(t),
    ensures (rank(t)>=accepted())==(value(t)>=history::prime())
{
    constants();
    if t.a==b()-1 && t.b==b()-2 {
        assert(rank(t)==total()-(b()-2)+t.c);
    } else {
        assert(rank(t)<total()-(b()-2));
    }
}
// z ranks the *actual* imported 48 bytes, not a synthetic draw accepted
// directly by the math. All 48-byte strings in the support have one ticket.
pub proof fn source_ticket(z:nat,k:nat,i:int)
    requires z<total(),k<=99,
    ensures supported(value(decode(z))), rank(digits(value(decode(z))))==z,
        law::next(k,i,value(decode(z)))==
            if k==99 {Outcome::Unscaled(i)} else if z>=accepted() {Outcome::Waiting(k+1)}
            else {Outcome::Scale(i,value(decode(z)))}
{
    decode_ticket(z);encode_ticket(decode(z));threshold(decode(z));
    law::classified(k,i,value(decode(z)));
}
pub open spec fn supported_history(h:Seq<Draw>) -> bool {
    history::valid(h) && forall|i:int| 0<=i<h.len() ==> match #[trigger] h[i] {
        Draw::Imported(bytes)=>supported(history::big_endian(bytes)), _=>true,
    }
}
pub proof fn returning_attempts(h:Seq<Draw>)
    requires supported_history(h),
    ensures history::attempts(h)<=100,
      match history::replay(h) {
        Outcome::Waiting(k) => k==h.len() && k<=99,
        Outcome::Unscaled(i) => 0<=i<100 && history::attempts(h)==i+1,
        Outcome::Scale(i,v) => 0<=i<99 && supported(v) && 0<v<history::prime() && history::attempts(h)==i+1,
      },
    decreases h.len()
{
    history::requested_bytes(h,0,0,0);history::exact_first_return(h);
    if h.len()>0 {
        let pre=h.drop_last();
        assert forall|i:int| 0<=i<pre.len() implies pre[i]==h[i] by {}
        returning_attempts(pre);
        match history::replay(pre) {
          Outcome::Waiting(k)=>{
            assert(k==pre.len() && k<=99);
            match h.last() {
            Draw::Imported(bytes)=>{
                assert(h[h.len()-1]==h.last());
                let v=history::big_endian(bytes);
                assert(supported(v));unrank_magnitude(v);encode_ticket(digits(v));
            },_=>{}
            }
          }, _=>{}
        }
    }
}
// The native program supplies these three literal blocks, including full
// counter wrap. The block primitive only needs injectivity on this key.
pub open spec fn perm(f:spec_fn(nat)->nat) -> bool {
    (forall|x:nat| x<b() ==> #[trigger] f(x)<b()) &&
    forall|x:nat,y:nat| #![trigger f(x), f(y)] x<b() && y<b() && f(x)==f(y) ==> x==y
}
pub open spec fn ctr(v:nat,i:nat) -> nat { (v+i)%b() }
pub open spec fn blocks(v:nat,f:spec_fn(nat)->nat) -> Triple {
    Triple{a:f(ctr(v,1)),b:f(ctr(v,2)),c:f(ctr(v,3))}
}
#[verifier::nonlinear]
pub proof fn concatenation(a:Seq<u8>,c:Seq<u8>)
    ensures history::big_endian(a+c)==history::big_endian(a)*history::radix(c.len())+history::big_endian(c),
    decreases c.len()
{
    if c.len()>0 {
        concatenation(a,c.drop_last());
        assert((a+c).drop_last() =~= a+c.drop_last());
        assert((a+c).last()==c.last());
    } else {assert(a+c =~= a);}
}
pub proof fn source_bytes(v:nat,f:spec_fn(nat)->nat,x:Seq<u8>,y:Seq<u8>,z:Seq<u8>)
    requires v<b(),perm(f), x.len()==16,y.len()==16,z.len()==16,
        history::big_endian(x)==f(ctr(v,1)),history::big_endian(y)==f(ctr(v,2)),history::big_endian(z)==f(ctr(v,3)),
    ensures supported(history::big_endian(x+y+z)), history::big_endian(x+y+z)==value(blocks(v,f))
{
    assert(ctr(v,1)!=ctr(v,2) && ctr(v,1)!=ctr(v,3) && ctr(v,2)!=ctr(v,3));
    assert(good(blocks(v,f)));
    encode_ticket(blocks(v,f));
    concatenation(x,y);concatenation(x+y,z);
    assert(history::radix(16)==b()) by(compute);
}
pub proof fn native_import(h:Seq<Draw>,k:nat,v:nat,f:spec_fn(nat)->nat,x:Seq<u8>,y:Seq<u8>,z:Seq<u8>)
    requires history::valid(h), history::replay(h)==Outcome::Waiting(k),
        v<b(),perm(f),x.len()==16,y.len()==16,z.len()==16,
        history::big_endian(x)==f(ctr(v,1)),history::big_endian(y)==f(ctr(v,2)),history::big_endian(z)==f(ctr(v,3)),
    ensures k<=99, supported(history::big_endian(x+y+z)),
        history::replay(h.push(Draw::Imported(x+y+z)))=={
            let n=history::big_endian(x+y+z);
            if k==99 {Outcome::Unscaled(h.len() as int)} else if n>=history::prime() {Outcome::Waiting(k+1)}
            else {Outcome::Scale(h.len() as int,n)}
        }
{
    source_bytes(v,f,x,y,z);
    law::real_prefix(h,k,x+y+z);
    let n=history::big_endian(x+y+z);
    law::classified(k,h.len() as int,n);
    unrank_magnitude(n);encode_ticket(digits(n));
}
pub proof fn illustrative_support()
    ensures !supported(1), good(decode(0)), value(decode(0))==b()+2,
            value(decode(accepted()))==history::prime()
{
    assert(!supported(1) && good(decode(0)) && value(decode(0))==b()+2 &&
           value(decode(accepted()))==history::prime()) by(compute);
}
// For any event with g distinct triples and r repeated triples, compare a
// uniform permutation's three evaluated blocks with three independent blocks.
#[verifier::nonlinear]
pub proof fn distance(g:nat,r:nat)
    requires g<=total(),r<=law::alphabet()-total(),
    ensures g*law::alphabet()-(g+r)*total()<=(law::alphabet()-total())*total(),
        (g+r)*total()-g*law::alphabet()<=(law::alphabet()-total())*total(),
        law::alphabet()-total()==b()*(3*b()-2),
        (law::alphabet()-total())*b()*b()==(3*b()-2)*law::alphabet()
{}
#[verifier::nonlinear]
pub proof fn attained_distance()
    ensures (law::alphabet()-total())*b()*b()==(3*b()-2)*law::alphabet(),
            law::alphabet()>total(),total()>0,
            total()*law::alphabet()-total()*total()==(law::alphabet()-total())*total()
{ distance(total(),0); }
} // verus!
