//! Instantiate the record-wide rounds with the enrolled Qwen table traversal.
pub use confined_inference::tokenizer;
mod record_piece_merges;
mod bpe_tables;
use record_piece_merges::{PairRow,PairTable,Slot};
use vstd::prelude::*;

include!("pick.rs");

verus! {
struct Pinned;
impl PairTable for Pinned {
    #[inline(never)]
    fn get(&self,a:u32,b:u32)->(v:(u32,u32)) {
        bpe_tables::pair(tokenizer::verified_tables::MERGES,a,b,0,151387)
    }
}
}

fn run(pieces:&[&[u8]]) {
    let mut slots=[Slot{group:261,token:0};262];
    let mut rows=[PairRow{rank:0,token:0,internal:false};261];
    let mut cursor=0;
    let mut expected=Vec::new();
    for (group,piece) in pieces.iter().enumerate() {
        let mut scratch=[0;261];
        let mut output=[0;261];
        let n=tokenizer::verified_bpe::bpe(piece,&mut scratch,&mut output).unwrap();
        expected.extend(output[..n].iter().map(|t|(group as u32,*t)));
        for byte in *piece {
            slots[cursor]=Slot{group:group as u32,token:bpe_tables::byte_token(*byte)};
            cursor+=1;
        }
    }
    record_piece_merges::reduce_record(&Pinned,&mut slots,&mut rows,Ghost::assume_new());
    let actual:Vec<_>=slots.iter().map(|s|(s.group,s.token)).collect();
    expected.resize(262,(261,0));
    assert_eq!(actual,expected);
}

fn main() {
    run(&[]);
    run(&[b"",b"hello",b"",b"hello",b"ab",b"c",b"d",b""]);
    run(&[&[b'a';261]]);
    let singletons=vec![&b"a"[..];261];
    run(&singletons);
    println!("record-wide and independent Qwen piece reductions matched all 262 slots");
}
