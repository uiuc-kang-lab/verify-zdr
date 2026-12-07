use stopped_header::tester::verdict;

fn main() {
    let mut header = [0usize; 5];
    let mut joint = [0usize; 5];
    let mut missed = 0usize;
    let mut wrong_threshold = 0usize;
    let mut word = vec![0u8; 384 + 8191];
    word[88..92].copy_from_slice(&256u32.to_be_bytes());
    for bits in 0u16..8192 {
        let full = 384 + usize::from(bits);
        let correct = (256 + u32::from(bits)).to_be_bytes();
        for k in 0..5 {
            let at = Some(88 + k);
            let h = word[88..88+k] == correct[..k];
            header[k] += usize::from(h);
            let end = if bits % 2 == 0 { full } else { full - 1 };
            let yes = verdict(&word[..end], at, bits, k);
            assert_eq!(yes, h && bits % 2 == 0);
            joint[k] += usize::from(yes);
            assert!(!verdict(&word[..full], None, bits, k));
            assert!(!verdict(&word[..full], Some(full+1), bits, k));
            if k > 0 {
                assert!(!verdict(&word[..full], Some(87+k), bits, k));
                missed += 1;
            }
            assert!(!verdict(&word[..full-1], at, bits, k));
            wrong_threshold += 1;
        }
    }
    assert_eq!(header,[8192,8192,8192,256,1]);
    assert_eq!(joint,[4096,4096,4096,128,1]);
    println!("header {:?}; joint {:?}; incomplete {}; below {}",header,joint,missed,wrong_threshold);
}
