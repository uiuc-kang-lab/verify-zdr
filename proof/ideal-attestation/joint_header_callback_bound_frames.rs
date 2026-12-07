use joint_header_callback_bound::header_round::{acknowledged, commit};
use joint_header_callback_bound::ordinary::header_deadline::Observation;
use joint_header_callback_bound::ordinary::{FrameWrite, Phase, Transfer};

fn writer(body: u32) -> FrameWrite {
    let mut w = FrameWrite::new(Phase::Response, vec![0; (body + 26) as usize]).unwrap();
    assert_eq!(w.advance(Transfer::Progress(2)), [0, 0]);
    w
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn main() {
    let owner = (1, 9);
    let profile = [
        Observation { chunk: vec![1, 0], tickets: 5 },
        Observation { chunk: vec![0], tickets: 2 },
        Observation { chunk: vec![1, 0], tickets: 2 },
    ];
    let action = commit(owner, 230, &[0, 0], &profile).unwrap();
    assert_eq!(action.published(), &[1, 0]);
    for body in [0, 230] {
        for count in [1, 2] {
            let result = acknowledged(&mut writer(body), &mut writer(230), count, 230, &action);
            assert_eq!(result.owner, owner);
            println!("{body} {count} {} {}", hex(&result.source), hex(&result.peer));
        }
    }
}
