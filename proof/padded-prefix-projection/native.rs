mod projection;

fn main() {
    for n in [0usize, 1, 257, 61_470] {
        let ciphertext: Vec<u8> = (0..n).map(|i| (i % 251) as u8).collect();
        let frame: Vec<u8> = (n as u32).to_be_bytes().into_iter()
            .chain(ciphertext.iter().copied()).collect();
        for k in [0, 1, 2, 3, 4, 5.min(frame.len()), frame.len()] {
            let p = projection::project(&ciphertext, k);
            assert_eq!(p.bytes.as_slice(), &frame[..k]);
            assert_eq!((p.header, p.body, p.copied), (k.min(4), k.saturating_sub(4), k));
        }
    }
}
