//! Select a row using arbitrary-width unsigned little-endian weights and rank.
use vstd::prelude::*;
use crate::{application as a,sampler};
verus! {
pub open spec fn radix(n:nat)->nat decreases n {if n==0 {1}else{256*radix((n-1) as nat)}}
pub open spec fn value(b:Seq<u8>)->nat decreases b.len() {
    if b.len()==0 {0}else{value(b.drop_last())+radix((b.len()-1) as nat)*b.last() as nat}
}
proof fn limb(b:Seq<u8>,i:int)
    requires 0<=i<b.len(),
    ensures value(b.take(i+1))==value(b.take(i))+radix(i as nat)*b[i] as nat,
{
    let next=b.take(i+1);assert(next.drop_last() =~= b.take(i));assert(next.last()==b[i]);
}
proof fn bounded(b:Seq<u8>) ensures value(b)<radix(b.len()),decreases b.len(),
{
    if b.len()>0 {
        bounded(b.drop_last());
        let p=radix(b.drop_last().len());let low=value(b.drop_last());let high=b.last() as nat;
        assert(low+p*high<256*p) by(nonlinear_arith) requires low<p,high<256;
    }
}
fn subtract(a:&[u8],b:&[u8],d:&mut [u8])->(underflow:bool)
    requires a.len()==b.len(),a.len()==old(d).len(),
    ensures final(d).len()==a.len(),underflow==(value(a@)<value(b@)),
        !underflow ==> value(final(d)@)+value(b@)==value(a@),
{
    let mut i=0usize;let mut borrow=0u16;
    while i<a.len()
        invariant i<=a.len(),a.len()==b.len()==d.len(),borrow<=1,
            value(a@.take(i as int))+radix(i as nat)*(borrow as nat)
                ==value(d@.take(i as int))+value(b@.take(i as int)),
        decreases a.len()-i,
    {
        let aa=a[i] as u16;let bb=b[i] as u16;let need=bb+borrow;
        let (digit,next)=if aa<need{((aa+256-need) as u8,1u16)}else{((aa-need) as u8,0u16)};
        let ghost before=d@;d[i]=digit;
        proof {
            assert(before.take(i as int) =~= d@.take(i as int));
            limb(a@,i as int);limb(b@,i as int);limb(d@,i as int);
            let p=radix(i as nat);let carry=borrow as nat;let next=next as nat;
            assert(aa as nat+256*next==digit as nat+bb as nat+carry);
            assert(p*(aa as nat)+(256*p)*next==p*(digit as nat)+p*(bb as nat)+p*carry)
                by(nonlinear_arith) requires aa as nat+256*next==digit as nat+bb as nat+carry;
        }
        borrow=next;i+=1;
    }
    proof {
        assert(a@.take(i as int) =~= a@);assert(b@.take(i as int) =~= b@);assert(d@.take(i as int) =~= d@);
        bounded(d@);
    }
    borrow!=0
}
pub fn select<X>(weights:&[Vec<u8>],rank:&[u8],Ghost(l):Ghost<a::Law<X>>)->(out:Option<usize>)
    requires weights.len()==l.len(),forall|j:int|0<=j<l.len() ==> {
        let row=#[trigger] weights@[j];row.len()==rank.len() && value(row@)==l[j].1},
    ensures match out {Some(i)=>i<l.len() && sampler::draw(l,value(rank@))==Some(l[i as int].0)
        && sampler::mass(l.take(i as int))<=value(rank@)<sampler::mass(l.take(i as int))+l[i as int].1,
        None=>sampler::draw(l,value(rank@)).is_none()},
{
    let mut left=vec![0u8;rank.len()];left.as_mut_slice().copy_from_slice(rank);let mut scratch=vec![0u8;rank.len()];let mut i=0usize;
    assert(l.take(0).len()==0);
    while i<weights.len()
        invariant i<=weights.len(),weights.len()==l.len(),left.len()==scratch.len()==rank.len(),
            value(rank@)==sampler::mass(l.take(i as int))+value(left@),
            forall|j:int|0<=j<l.len() ==> {
                let row=#[trigger] weights@[j];row.len()==rank.len() && value(row@)==l[j].1},
        decreases weights.len()-i,
    {
        let row=&weights[i];
        if subtract(&left,row,&mut scratch){
            proof{sampler::interval(l,i as int,value(rank@));}return Some(i);
        }
        proof {let next=l.take(i+1);assert(next.drop_last() =~= l.take(i as int));assert(next.last()==l[i as int]);}
        let tmp=left;left=scratch;scratch=tmp;i+=1;
    }
    proof{assert(l.take(i as int) =~= l);sampler::extent(l,value(rank@));}
    None
}
}
