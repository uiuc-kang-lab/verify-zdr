use handoff_calibration::{handoff_profile_policy::{from_public_bins, from_public_profile}, header_deadline::{Bin, Observation}};

fn bin(ciphertext_length: u32, weight: u64) -> Bin {
    Bin { bytes: ciphertext_length.to_be_bytes().to_vec(), weight }
}

fn main() {
    let bins = [bin(26, 3), bin(31, 7), bin(32, 2)];
    let choice = from_public_bins(9, 10, &bins);
    assert_eq!(choice.address(), 9);
    assert_eq!(choice.selected(), Some(5));
    assert_eq!(from_public_bins(9, 10, &[bin(26, 4), bin(31, 4)]).selected(), Some(0));
    assert_eq!(from_public_bins(9, 5, &[bin(31, 1)]).selected(), Some(5));
    assert_eq!(from_public_bins(9, 5, &[bin(32, 1)]).selected(), None);
    assert_eq!(from_public_bins(9, 5, &[bin(25, 1)]).selected(), None);
    let short = [Bin { bytes: vec![0, 0, 0], weight: 1 }];
    assert_eq!(from_public_bins(9, 10, &short).selected(), None);
    assert_eq!(from_public_bins(9, 10, &[]).selected(), None);
    let observations = [
        Observation { chunk: vec![0, 0, 0], tickets: 6 },
        Observation { chunk: 31u32.to_be_bytes().to_vec(), tickets: 3 },
        Observation { chunk: 29u32.to_be_bytes().to_vec(), tickets: 1 },
    ];
    assert_eq!(from_public_profile(4, 5, &observations).0.selected(), Some(5));
    assert_eq!(from_public_profile(4, 5, &[]).0.selected(), None);
    let overflow = [Observation { chunk: vec![0], tickets: u64::MAX }, Observation { chunk: vec![0], tickets: 1 }];
    assert_eq!(from_public_profile(4, 5, &overflow).0.selected(), None);
    assert_eq!(from_public_profile(4, 61441, &observations).0.selected(), None);
    println!("11 addressed decisions checked on public tables and weighted header prefixes");
}
