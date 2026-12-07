//! Ordered completed libc body costs for the enrolled AVX2 genuine prepare frame.
use crate::instruction_count_game as game;
use vstd::prelude::*;

verus! {

pub open spec fn cost(i:nat)->nat {
    if i<9 {
        seq![77nat,77,35,77,196,91,91,196,133][i as int]
    } else if i<792 {
        seq![35nat,52,35][(i-9)%3]
    } else if i<800 {
        seq![133nat,77,136,77,133,133,77,35][i-792]
    } else {0}
}

pub proof fn completed()
    ensures
        game::tokenizer_libc(|i:nat|cost(i),800)==33_616,
        game::tokenizer_total(|i:nat|cost(i))==12_430_503_833,
        game::tokenizer_count(game::TokenizerWindow{
            input:None,libc:|i:nat|cost(i),begin:0,end:12_430_503_833})==12_430_503_833,
{
    assert(game::tokenizer_libc(|i:nat|cost(i),800)==33_616) by(compute_only);
}

}
