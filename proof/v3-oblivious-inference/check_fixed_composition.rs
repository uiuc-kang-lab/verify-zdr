//! Check the bounded composition implementation against the tokenizer model.
use confined_inference::tokenizer::verified_core::word;
use confined_inference::tokenizer::verified_tables::COMPOSITIONS;
#[cfg(verus_keep_ghost)]
use confined_inference::tokenizer::{
    verified_core::{word_value,pair_search},
    verified_normalization::compose_value,
};
mod composition_scan;
use confined_inference::tokenizer::verified_tables::COMBINING;
#[cfg(verus_keep_ghost)]
use confined_inference::tokenizer::{
    verified_core::single_search,
    verified_normalization::{combining_value,compose_from,compose_model,compose_step},
};
mod combining_scan;
mod fixed_composition;
use vstd::prelude::*;

verus! {
fn combining(cp:u32) -> (out:u32)
    ensures out==combining_value(cp),
{ combining_scan::lookup(COMBINING,cp,0,810) }
}

fn main() {
    for row in COMPOSITIONS.chunks_exact(12) {
        let word = |i| u32::from_le_bytes(row[i..i+4].try_into().unwrap());
        assert_eq!(composition_scan::pair(word(0),word(4)),word(8) as u64);
    }
    for l in 0..19 {
        for v in 0..21 {
            let lv = 0xac00 + 588*l + 28*v;
            assert_eq!(composition_scan::pair(0x1100+l,0x1161+v),lv as u64);
            for t in 1..28 {
                assert_eq!(composition_scan::pair(lv,0x11a7+t),(lv+t) as u64);
            }
        }
    }
    for (left,right) in [(0,0), (u32::MAX,u32::MAX), (0x1113,0x1161),
                         (0xac01,0x11a8), (0xac00,0x11c3)] {
        assert_eq!(composition_scan::pair(left,right),composition_scan::NONE);
    }
    let cases: &[(&[u32], &[u32])] = &[
        (&[], &[]),
        (&[0,0x301], &[0,0x301]),
        (&[0x1100,0x1161,0x11a8], &[0xac01]),
        (&[0x301,0x65,0x301], &[0x301,0xe9]),
        (&[0x41,0x305,0x301], &[0x41,0x305,0x301]),
        (&[0x41,0x327,0x301], &[0xc1,0x327]),
    ];
    for &(input,expected) in cases {
        let mut chars=[u32::MAX;165];
        chars[..input.len()].copy_from_slice(input);
        let n=fixed_composition::bounded(&mut chars,input.len());
        assert_eq!(&chars[..n],expected);
    }
    println!("all enrolled pair rows, Hangul combinations and padded sequence controls passed");
}
