//! Ordered completed libc body costs for the enrolled scalar genuine prepare frame.
use crate::instruction_count_game as game;
use vstd::prelude::*;

verus! {

pub open spec fn cost(i:nat)->nat {
    if i<9 {
        seq![134nat,134,50,134,367,162,162,367,248][i as int]
    } else if i<792 {
        seq![50nat,73,50][(i-9)%3]
    } else if i<800 {
        seq![248nat,134,229,134,248,248,134,50][i-792]
    } else {0}
}

pub proof fn completed()
    ensures
        game::tokenizer_libc(|i:nat|cost(i),800)==48_336,
        game::tokenizer_total(|i:nat|cost(i))==12_430_518_553,
        game::tokenizer_count(game::TokenizerWindow{
            input:None,libc:|i:nat|cost(i),begin:0,end:12_430_518_553})==12_430_518_553,
{
    assert(game::tokenizer_libc(|i:nat|cost(i),800)==48_336) by(compute_only);
}

}
