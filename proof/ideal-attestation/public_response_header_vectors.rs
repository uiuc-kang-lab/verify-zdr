use public_response_header::{fixed_response_prefix, FrameWrite, Phase, Transfer};

fn main() {
    let mut cuts = 0;
    for cap in [0u32, 1, 17, 229, 230, 231, 512, 61_440] {
        let mut candidates = vec![0, 1, 228, 229, 230, 231, 255, 256, cap.saturating_sub(1), cap];
        candidates.sort_unstable();
        candidates.dedup();
        for body in candidates.into_iter().filter(|&n| n <= cap) {
            let size = body + 26;
            let header = size.to_be_bytes();
            let forced = if cap == 0 { 4 } else if cap <= 229 { 3 } else { 2 };
            let mut writer = FrameWrite::new(Phase::Response, vec![0; size as usize]).unwrap();
            let mut written = Vec::new();
            for cut in 0..=4 {
                assert_eq!(written, header[..cut]);
                assert_eq!(fixed_response_prefix(cap, cut), written[..cut.min(forced)]);
                assert!(writer.advance(Transfer::Interrupted).is_empty());
                if cut < 4 {
                    written.extend_from_slice(writer.advance(Transfer::Progress(1)));
                }
                cuts += 1;
            }
        }
    }
    println!("{cuts} acknowledged header cuts, including interruptions and negotiated limits 0, 229 and 230");
}
