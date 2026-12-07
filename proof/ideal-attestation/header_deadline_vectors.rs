use header_deadline_mass::{FrameWrite, Phase, Transfer};
use header_deadline_mass::header_deadline::{accept_with_limit, prepare, publish, Bin, Observation};
use std::collections::BTreeMap;

type Rows = Vec<(Vec<u8>, u64)>;
type Groups = BTreeMap<Vec<u8>, Rows>;

fn scores(rows: &Rows, action: Option<&[u8]>) -> u64 {
    rows.iter().filter(|(due, _)| action.is_some_and(|a| a.starts_with(due)))
        .map(|(_, weight)| *weight).sum()
}

// Each case supplies a whole law before the responder commits to its offer.
fn exercise(cap: u32, start: usize, cases: &[(u32, usize, u64)]) -> Vec<(u64, u64)> {
    let mut expected = Groups::new();
    let mut observed = Groups::new();
    for &(body, accepted, weight) in cases {
        assert!(body <= cap && accepted > 0 && start + accepted <= 4);
        let header = (body + 26).to_be_bytes();
        expected.entry(header[..start].to_vec()).or_default()
            .push((header[start..start + accepted].to_vec(), weight));
        let mut w = FrameWrite::new(Phase::Response, vec![0; (body + 26) as usize]).unwrap();
        let prefix = if start == 0 { Vec::new() } else { accept_with_limit(&mut w, start, cap).to_vec() };
        assert!(w.advance(Transfer::Interrupted).is_empty());
        let chunk = accept_with_limit(&mut w, accepted, cap).to_vec();
        observed.entry(prefix).or_default().push((chunk, weight));
    }
    assert_eq!(observed, expected);
    let mut results = Vec::new();
    for (prefix, sample) in &observed {
        let rows = &expected[prefix];
        let total = rows.iter().map(|(_, weight)| weight).sum::<u64>();
        let reference = sample.iter().map(|(bytes, tickets)| Observation {
            chunk: bytes.clone(), tickets: *tickets
        }).collect::<Vec<_>>();
        let bins = prepare(cap, prefix, &reference).unwrap();
        let permitted = (0..=cap).map(|n| (n + 26).to_be_bytes())
            .filter(|word| word.starts_with(prefix)).collect::<Vec<_>>();
        assert_eq!(bins.len(), permitted.len());
        let mut best = 0;
        for (bin, word) in bins.iter().zip(&permitted) {
            assert_eq!(bin.bytes.as_slice(), &word[start..]);
            assert_eq!(bin.weight, scores(rows, Some(&bin.bytes)));
            best = best.max(bin.weight);
        }
        let action = publish(&bins).unwrap();
        assert_eq!(scores(rows, Some(action)), best);
        let policies = [None, Some(action), bins.first().map(|b| b.bytes.as_slice()),
            bins.last().map(|b| b.bytes.as_slice())];
        for left in policies {
            for right in policies {
                assert!(2 * (total - scores(rows, left)) + 3 * (total - scores(rows, right))
                    >= 5 * (total - best));
            }
        }
        results.push((total, total - best));
    }
    results
}

fn main() {
    let mut n = 0;
    for (cap, lengths) in [(0, vec![(0, 8)]), (229, vec![(0, 4), (1, 4), (229, 1)]),
        (230, vec![(0, 3), (1, 1), (230, 0), (230, 3)]),
        (61440, vec![(0, 2), (0, 2), (1, 5), (230, 6), (61440, 1)])] {
        for start in 0..4 {
            for accepted in 1..=4 - start {
                let cases = lengths.iter().map(|&(body, weight)| (body, accepted, weight)).collect::<Vec<_>>();
                n += exercise(cap, start, &cases).len();
            }
        }
    }
    // The two accepted counts have distinct best offers. Reading the future count
    // would score 13. One legal offer chosen before the acknowledgement scores 7.
    let joint = exercise(230, 2, &[(0, 1, 4), (1, 1, 3), (230, 2, 6)]);
    assert_eq!(joint, [(13, 6)]);
    assert!(prepare(61441, &[], &[]).is_none());
    assert!(prepare(1, &[0;4], &[]).is_none());
    assert!(publish(&prepare(0, &[1], &[]).unwrap()).is_none());
    let overflow = [Observation { chunk: vec![0], tickets: u64::MAX }, Observation { chunk: vec![0], tickets: 1 }];
    assert!(prepare(1, &[], &overflow).is_none());
    assert_eq!(publish(&[Bin { bytes: vec![0], weight: 9 }, Bin { bytes: vec![1], weight: 9 }]), Some(&[0][..]));
    println!("{n} fixed-cut groups plus mixed acknowledgements: 6 of 13 miss at optimum; all admissible offers scored");
}
