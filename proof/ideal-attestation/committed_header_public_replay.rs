use committed_header_writes::{FrameWrite, Phase, Transfer};
use committed_header_writes::committed_header::{commit, Run};
use committed_header_writes::header_deadline::Observation;
use std::io::{self, BufRead};

fn header(text: &str) -> [u8; 4] {
    u32::from_str_radix(text, 16).unwrap().to_be_bytes()
}

fn main() {
    let mut lines = io::stdin().lock().lines().map(Result::unwrap);
    let mut profile = Vec::new();
    for _ in 0..2 {
        let fit = lines.next().unwrap();
        let value = header(fit.strip_prefix("fit ").unwrap());
        profile.push(Observation { chunk: value.to_vec(), tickets: 1 });
    }
    let mut committed = Vec::new();
    let mut first = 0;
    let mut complete = 0;
    for _ in 0..2 {
        // Choose a full header before reading the held-out response or its acknowledgements.
        let choice = commit(61_440, &[], &profile).unwrap();
        let offered: [u8; 4] = choice.pending().try_into().unwrap();
        committed.push(format!("{:08x}", u32::from_be_bytes(offered)));
        let case = lines.next().unwrap();
        let mut parts = case.split_whitespace();
        assert_eq!(parts.next(), Some("check"));
        let actual = header(parts.next().unwrap());
        let payload_size = u32::from_be_bytes(actual) as usize;
        let source = FrameWrite::new(Phase::Response, vec![0; payload_size]).unwrap();
        let mut pair = Run::start(choice, source);
        assert_eq!(pair.pending(), offered.as_slice());
        let mut cursor = 0;
        for (i, text) in parts.enumerate() {
            let n: usize = text.parse().unwrap();
            assert!(0 < n && n <= 4 - cursor);
            assert_eq!(pair.pending(), &offered[cursor..]);
            let step = pair.advance(Transfer::Progress(n)).unwrap();
            assert_eq!(step.count, n);
            assert_eq!(step.different, offered[cursor..cursor+n] != actual[cursor..cursor+n]);
            if i == 0 && !step.different { first += 1; }
            cursor += n;
        }
        assert_eq!(cursor, 4);
        assert!(pair.pending().is_empty());
        assert_eq!(pair.disagreed(), offered != actual);
        if !pair.disagreed() { complete += 1; }
    }
    assert!(lines.next().is_none());
    println!("zero-byte-prefix commitments {}", committed.join(" "));
    println!("matched {first}/2 first relay header pieces and {complete}/2 completed headers");
}
