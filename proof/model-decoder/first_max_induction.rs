// The prefix invariants use the real generation choice and raw binary32 input.
use crate::{generation_verified, kernels};
use vstd::prelude::*;
use vstd::float::FloatBitsProperties;

verus! {

pub open spec fn finite_prefix(s: Seq<f32>, n: int) -> bool {
    forall|j: int| 0 <= j < n ==> (#[trigger] s[j].to_bits_spec() & 0x7fff_ffff) < 0x7f80_0000u32
}

pub open spec fn key(s: Seq<f32>, i: int) -> u32 {
    kernels::score_key(s[i].to_bits_spec())
}

pub open spec fn winner(s:Seq<f32>, n: int, best: int) -> bool {
    0 <= best < n &&
    (forall|j:int| 0 <= j < n ==> #[trigger] key(s,j) <= key(s,best)) &&
    (forall|j:int| 0 <= j < best ==> #[trigger] key(s,j) < key(s,best))
}

pub proof fn scan(s:Seq<f32>, i:int)
    requires 0 <= i < s.len(), finite_prefix(s,i),
    ensures ((s[i].to_bits_spec() & 0x7fff_ffff) < 0x7f80_0000u32) <==> finite_prefix(s,i+1),
        (s[i].to_bits_spec() & 0x7fff_ffff) >= 0x7f80_0000u32 ==>
            exists|j:int| 0<=j<s.len() && (#[trigger] s[j].to_bits_spec() & 0x7fff_ffff) >= 0x7f80_0000u32,
{}

pub proof fn init(s:Seq<f32>)
    requires s.len()>0,
    ensures finite_prefix(s,0),winner(s,1,0),
{}

pub proof fn update(s:Seq<f32>, i:int,b:int)
    requires 0 < i < s.len(),winner(s,i,b),
    ensures winner(s,i+1,if key(s,b)<key(s,i){i}else{b}),
{}

pub proof fn finish(s:Seq<f32>, b:usize)
    requires s.len()==151936,finite_prefix(s,s.len() as int),winner(s,s.len() as int,b as int),
    ensures b<s.len(),kernels::is_first_max(s,b), generation_verified::choice(s)==b,
{
    assert forall|j:int| 0<=j<s.len() implies !kernels::nan_bits(#[trigger] s[j].to_bits_spec()) by {
        assert((s[j].to_bits_spec() & 0x7fff_ffff) < 0x7f80_0000u32);
    }
    assert forall|j:int| 0 <= j < s.len() implies
        kernels::score_key(#[trigger] s[j].to_bits_spec()) <= kernels::score_key(s[b as int].to_bits_spec()) by {
        assert(key(s,j)<=key(s,b as int));
    }
    assert forall|j:int| 0 <= j < b implies
        kernels::score_key(#[trigger] s[j].to_bits_spec()) < kernels::score_key(s[b as int].to_bits_spec()) by {
        assert(key(s,j)<key(s,b as int));
    }
    generation_verified::unique_choice(s,b);
}

pub open spec fn fold(s:Seq<f32>, n:nat) -> int
    decreases n,
{
    if n<=1 {0} else {
        let b=fold(s,(n-1) as nat);
        if key(s,b)<key(s,n-1) {n-1} else {b}
    }
}

pub proof fn ranks(s:Seq<f32>, n:nat)
    requires 1<=n<=s.len(),
    ensures winner(s,n as int,fold(s,n)),
    decreases n,
{
    if n==1 {init(s);} else {
        ranks(s,(n-1) as nat); update(s,n-1,fold(s,(n-1) as nat));
    }
}

pub proof fn first_bad(s:Seq<f32>,n:nat)
    requires n<=s.len(), !finite_prefix(s,n as int),
    ensures exists|j:int| 0<=j<n && finite_prefix(s,j) && (#[trigger] s[j].to_bits_spec() & 0x7fff_ffff)>=0x7f80_0000u32,
    decreases n,
{
    if n>0 {
        if finite_prefix(s,n-1) { scan(s,n-1); } else { first_bad(s,(n-1) as nat); }
    }
}

pub proof fn selection(s:Seq<f32>)
    requires s.len()==151936,
    ensures finite_prefix(s,151936) ==> generation_verified::choice(s) as int == fold(s,151936),
        !finite_prefix(s,151936) ==> exists|j:int| 0<=j<151936 && finite_prefix(s,j)
                                     && (#[trigger] s[j].to_bits_spec() & 0x7fff_ffff)>=0x7f80_0000u32,
{
    if finite_prefix(s,151936) {
        ranks(s,151936); finish(s,fold(s,151936) as usize);
    } else {first_bad(s,151936);}
}

} // verus!
