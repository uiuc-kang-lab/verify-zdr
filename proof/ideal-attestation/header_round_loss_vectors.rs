use header_round_loss::header_round::{acknowledged, commit};
use header_round_loss::ordinary::{FrameWrite, Phase, Transfer};
use header_round_loss::ordinary::header_deadline::Observation;

const OWNER: (usize, usize) = (2, 5);
const CAP: u32 = 230;

// The first round advances both actual response writers to the same public cut.
// The next three fair bits select one of eight possible continuation blocks.
fn after_first_round(body: u32) -> (FrameWrite, Vec<u8>) {
    let mut writer = FrameWrite::new(Phase::Response, vec![0; (body + 26) as usize]).unwrap();
    let public = writer.advance(Transfer::Progress(2)).to_vec();
    (writer, public)
}

fn main() {
    let (mut initial, prefix) = after_first_round(0);
    assert_eq!(prefix, [0, 0]);
    assert!(initial.advance(Transfer::Interrupted).is_empty());
    // The six common positive-write blocks induce this public reference table.
    let profile: Vec<_> = (0..6).map(|block| Observation {
        chunk: if block < 4 { vec![0] } else { vec![1, 0] }, tickets: 1
    }).collect();
    let offer = commit(OWNER, CAP, &prefix, &profile).unwrap();
    assert_eq!(offer.published(), [0, 26]);
    let mut misses = 0;
    let mut residual = 0;
    let mut public = 0;
    let mut private = 0;
    for block in 0..8 {
        let feedback = (false, block == 0 || block == 4);
        let recipients = (OWNER, if matches!(block, 1 | 4 | 7) { (2,6) } else { OWNER });
        let (left, right, failed) = if block < 6 {
            let (body, count) = if block < 4 { (0, 1) } else { (230, 2) };
            let (mut source, l) = after_first_round(body);
            let (mut peer, r) = after_first_round(0);
            assert_eq!(l, prefix);
            assert_eq!(r, prefix);
            let observation = acknowledged(&mut source, &mut peer, count, CAP, &offer);
            assert_eq!(observation.owner, OWNER);
            assert_eq!(observation.source, profile[block].chunk);
            let failed = observation.source != observation.peer;
            ((observation.owner,observation.source), (observation.owner,observation.peer), failed)
        } else {
            // Nonheader event: a different public owner on block 6.
            ((OWNER, vec![]), (if block == 6 { (7,1) } else {OWNER}, vec![]), false)
        };
        misses += u32::from(failed);
        let changed = left != right || feedback.0 != feedback.1;
        residual += u32::from(!failed && changed);
        public += u32::from(changed);
        private += u32::from(!changed && recipients.0 != recipients.1);
    }
    assert_eq!((misses,residual,public,private), (2,2,4,2));
    println!("8 continuation blocks after matching first write: 2 header misses + 2 residual = 4 public first differences; 2 private first differences");
}
