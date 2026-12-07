use committed_header_writes::committed_header::{commit, Run};
use committed_header_writes::header_deadline::Observation;
use committed_header_writes::{FrameWrite, Phase, Transfer};

fn writer(body: u32, start: usize) -> FrameWrite {
    let mut w = FrameWrite::new(Phase::Response, vec![0; (body + 26) as usize]).unwrap();
    if start > 0 {
        assert_eq!(w.advance(Transfer::Progress(start)), &(body + 26).to_be_bytes()[..start]);
    }
    w
}

#[derive(Copy, Clone)]
enum ResultAtWrite { Sent(usize), Interrupt, Stop }

fn run_case(cap: u32, prefix: &[u8], public_profile: &[Observation], expected: &[u8],
            source: u32, results: &[ResultAtWrite]) -> bool {
    use ResultAtWrite::*;
    let fixed = commit(cap, prefix, public_profile).unwrap();
    assert_eq!(fixed.pending(), expected);
    let mut session = Run::start(fixed, writer(source, prefix.len()));
    let source_word = (source + 26).to_be_bytes();
    assert_eq!(&source_word[..prefix.len()], prefix);
    let source_suffix = &source_word[prefix.len()..];
    let mut live = true;
    let mut count = 0;
    let mut any = false;
    for &result in results {
        let pending = if live { &expected[count..] } else { &[] };
        assert_eq!(session.pending(), pending);
        let transfer = match result { Sent(n) => Transfer::Progress(n), Interrupt => Transfer::Interrupted,
                                      Stop => Transfer::Stopped };
        let step = session.advance(transfer);
        assert_eq!(step.is_some(), live);
        if let Some(step) = step {
            let accepted = match result {
                Sent(n) if n > 0 && n <= pending.len() => n,
                Interrupt => 0,
                _ => { live = false; 0 },
            };
            let end = count + accepted;
            let difference = source_suffix[count..end] != expected[count..end];
            assert_eq!(step.count, accepted);
            assert_eq!(step.different, difference);
            count = end;
            live &= count < expected.len();
            any |= difference;
        }
        assert_eq!(session.disagreed(), any);
        assert_eq!(session.disagreed(), source_suffix[..count] != expected[..count]);
    }
    any
}

fn main() {
    use ResultAtWrite::*;
    let mut runs = 0;
    // Every partition of a header suffix, with a retry before and after every positive result.
    for &body in &[0u32, 1, 229, 230, 256] {
        let word = (26 + body).to_be_bytes();
        for &other in &[0u32, 1, 229, 230, 256] {
            for start in 0..4 {
                if word[..start] != (26 + other).to_be_bytes()[..start] { continue; }
                let prefix = &word[..start];
                let suffix = &word[start..];
                let profile = [Observation {chunk:suffix.to_vec(), tickets:1}];
                for mask in 0..(1usize << (suffix.len() - 1)) {
                    let mut script = vec![Interrupt];
                    let mut previous = 0;
                    for k in 1..=suffix.len() {
                        if k == suffix.len() || mask & (1 << (k - 1)) != 0 {
                            script.extend([Sent(k - previous), Interrupt]);
                            previous = k;
                        }
                    }
                    script.push(Stop);
                    assert_eq!(run_case(256, prefix, &profile, suffix, other, &script),
                               word != (26 + other).to_be_bytes());
                    runs += 1;
                    // Stopping, a zero acknowledgement, or an overrun closes both writers at this point.
                    for k in 0..=script.len() - 1 {
                        for terminal in [Stop, Sent(0), Sent(usize::MAX)] {
                            let mut partial = script[..k].to_vec();
                            partial.extend([terminal, Interrupt, Sent(1)]);
                            run_case(256, prefix, &profile, suffix, other, &partial);
                            runs += 1;
                        }
                    }
                }
            }
        }
    }
    // The third bytes differ and the fourth coincide. The first discrepancy persists.
    let known = [Observation {chunk:vec![0,26], tickets:1}];
    assert!(run_case(256, &[0,0], &known, &[0,26], 256, &[Sent(1), Interrupt, Sent(1)]));
    // All rows use the same public profile before their realized interruption, cut or stop.
    let profile = [Observation {chunk:vec![0], tickets:4}, Observation {chunk:vec![0], tickets:3},
                   Observation {chunk:vec![1,0], tickets:6}];
    let population: &[(u32, u64, &[ResultAtWrite])] = &[
        (0, 4, &[Interrupt, Sent(1), Stop]),
        (1, 3, &[Sent(1), Interrupt]),
        (230, 6, &[Sent(1), Interrupt, Sent(1)]),
        (230, 101, &[Interrupt, Stop, Sent(2)]),
        (230, 23, &[]),
    ];
    let mut loss = 0;
    for &(source, weight, script) in population {
        if run_case(230, &[0,0], &profile, &[0,26], source, script) { loss += weight; }
    }
    assert_eq!(loss, 6);
    assert!(commit(0, &[1], &[]).is_none());
    assert!(!run_case(61440, &[], &[], &[0,0,0,26], 61440, &[Interrupt, Stop, Sent(4)]));
    println!("{runs} partition and termination cases; 6 misses among 13 positive tickets and 0 among 124 empty tickets");
}
