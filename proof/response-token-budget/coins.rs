//! Finite count of the u16 words selecting each eligible public body-length rank.
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{
    lemma_div_is_ordered_by_denominator, lemma_fundamental_div_mod,
    lemma_fundamental_div_mod_converse,
};
use vstd::prelude::*;

verus! {

pub open spec fn chosen(word:u16,n:usize)->nat
    recommends n>0,
{ word as nat % n as nat }

/// The caller supplies the public word and number of eligible lengths.
pub fn rank(word:u16,n:usize)->(slot:usize)
    requires 1<=n<=145,
    ensures slot==chosen(word,n),slot<n,
{ (word as usize)%n }

/// Count all word values below end that return this rank.
pub open spec fn words(end:nat,n:usize,slot:usize)->nat
    recommends end<=65536, n>0,
    decreases end,
{
    if end==0 {0} else {
        let i=(end-1) as nat;
        words(i,n,slot) + if chosen(i as u16,n)==slot {1nat} else {0nat}
    }
}

proof fn prefix(end:nat,n:usize,slot:usize)
    requires end<=65536,1<=n<=145,slot<n,
    ensures words(end,n,slot)==end/(n as nat) + if slot<end%(n as nat) {1nat} else {0nat},
    decreases end,
{
    if end>0 {
        let i=(end-1) as nat;
        prefix(i,n,slot);
        let q=i/(n as nat);
        let r=i%(n as nat);
        lemma_fundamental_div_mod(i as int,n as int);
        assert(i==q*n+r) by(nonlinear_arith) requires i==n*q+r;
        assert(chosen(i as u16,n)==r);
        assert(words(end,n,slot)==words(i,n,slot)+(if slot==r {1nat} else {0nat}));
        if r+1==n {
            assert(end==(q+1)*n) by(nonlinear_arith) requires end==i+1,i==q*n+r,r+1==n;
            lemma_fundamental_div_mod_converse(end as int,n as int,q as int+1,0);
        } else {
            lemma_fundamental_div_mod_converse(end as int,n as int,q as int,r as int+1);
        }
    } else {
        lemma_fundamental_div_mod_converse(0,n as int,0,0);
    }
}

/// With one uniformly sampled u16 word, the probability is this count divided
/// by 65,536. Conditioning on a true body also requires independence of its rank.
pub proof fn exact(n:usize,slot:usize)
    requires 1<=n<=145,slot<n,
    ensures words(65536,n,slot)==65536nat/(n as nat)
                + if slot<65536nat%(n as nat) {1nat} else {0nat},
        n<=93 ==> words(65536,n,slot)>=704,
{
    prefix(65536,n,slot);
    if n<=93 {lemma_div_is_ordered_by_denominator(65536,n as int,93);}
}
}
