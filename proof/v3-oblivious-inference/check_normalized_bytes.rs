//! Check the enrolled byte encoder using the tokenizer model and ordinary UTF-8.
use confined_inference::tokenizer::{
    TokenizerError, verified_core::word, verified_tables::COMPOSITIONS,
};
#[cfg(verus_keep_ghost)]
use confined_inference::tokenizer::{verified_core::{pair_search,word_value},verified_normalization::{compose_value,encode_from}};
mod composition_scan;
mod fixed_normalized_bytes;
fn compare(input: &[u32]) {
    let mut expected = [0xa5;261];
    let mut used = 0;
    let mut result = Ok(0);
    for &cp in input {
        let Some(c) = char::from_u32(cp) else {
            result = Err(TokenizerError::InvalidToken);
            break;
        };
        let mut scratch = [0;4];
        let encoded = c.encode_utf8(&mut scratch).as_bytes();
        if encoded.len() > expected.len()-used {
            result = Err(TokenizerError::NormalizationTooSmall);
            break;
        }
        expected[used..used+encoded.len()].copy_from_slice(encoded);
        used += encoded.len();
        result = Ok(used);
    }
    let mut chars = [u32::MAX;165];
    chars[..input.len()].copy_from_slice(input);
    let mut bytes = [0xa5;261];
    assert_eq!(fixed_normalized_bytes::bounded(&chars,input.len(),&mut bytes),result);
    assert_eq!(bytes,expected);
}

fn main() {
    for cp in (0..=0x110000).chain([u32::MAX]) {
        let (bytes,n,valid)=fixed_normalized_bytes::scalar(cp);
        assert_eq!(valid,char::from_u32(cp).is_some());
        if let Some(c)=char::from_u32(cp) {
            assert_eq!(&bytes[..n],c.encode_utf8(&mut [0;4]).as_bytes());
        }
    }
    let mut chars=[0x10ffff;165];
    for n in 0..=165 { compare(&chars[..n]); }
    for cp in [0,0x7f,0x80,0x800,0x10000,0xd800,u32::MAX] {
        // 65 four-byte scalars leave exactly one remaining byte.
        chars[65]=cp;
        chars[66]=0xd800;
        compare(&chars[..67]);
    }
    println!("all scalar encodings, bounded lengths, exact capacity and first-error controls matched");
}
