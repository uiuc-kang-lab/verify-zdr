use confined_boundary::{effects, stream::{self, Checked, Raw, Step}};
use std::collections::VecDeque;

#[derive(Default)]
struct Scripted {
    input: Vec<u8>,
    cursor: usize,
    output: Vec<u8>,
    reads: VecDeque<Step>,
    writes: VecDeque<Step>,
    read_calls: usize,
    write_calls: usize,
    flush_calls: usize,
    flush_ok: bool,
}
struct Borrow<'a>(&'a mut Scripted);
impl Raw for Borrow<'_> {
    fn read_once(&mut self, bytes: &mut [u8]) -> Step {
        let state = &mut self.0;
        state.read_calls += 1;
        match state.reads.pop_front().expect("unexpected extra read") {
            Step::Progress(limit) => {
                let n = limit.min(bytes.len()).min(state.input.len() - state.cursor);
                bytes[..n].copy_from_slice(&state.input[state.cursor..state.cursor + n]);
                state.cursor += n;
                Step::Progress(n)
            },
            step => {
                // The primitive contract does not require preserving the
                // unreceived suffix on errors, so exercise that freedom too.
                bytes.fill(0xee);
                step
            },
        }
    }
    fn write_once(&mut self, bytes: &[u8]) -> Step {
        let state = &mut self.0;
        state.write_calls += 1;
        match state.writes.pop_front().expect("unexpected extra write") {
            Step::Progress(limit) => {
                let n = limit.min(bytes.len());
                state.output.extend_from_slice(&bytes[..n]);
                Step::Progress(n)
            },
            step => step,
        }
    }
    fn flush_once(&mut self) -> bool {
        self.0.flush_calls += 1;
        self.0.flush_ok
    }
}

#[test]
fn exact_read_preserves_progress_across_interruptions_and_short_reads() {
    let mut state = Scripted { input: b"request".to_vec(),
        reads: [Step::Interrupted, Step::Progress(2), Step::Interrupted,
            Step::Progress(1), Step::Progress(usize::MAX)].into(), ..Default::default() };
    let mut bytes = [0u8; 7];
    assert!(stream::read_exact(&mut Borrow(&mut state), &mut bytes));
    assert_eq!(&bytes, b"request");
    assert_eq!(state.cursor, 7);
    assert_eq!(state.read_calls, 5);
    assert_eq!(state.write_calls, 0);
    assert!(state.output.is_empty());
}

#[test]
fn read_failure_or_eof_keeps_every_received_prefix_without_extra_call() {
    for cut in 0..7 {
        for terminal in [Step::Failed, Step::Progress(0)] {
            let mut reads: VecDeque<_> = (0..cut).flat_map(|_| [Step::Interrupted, Step::Progress(1)]).collect();
            reads.push_back(terminal);
            let mut state = Scripted { input: b"request".to_vec(), reads, ..Default::default() };
            let mut bytes = [0u8; 7];
            assert!(!stream::read_exact(&mut Borrow(&mut state), &mut bytes));
            assert_eq!(&bytes[..cut], &b"request"[..cut]);
            assert_eq!(state.cursor, cut);
            assert_eq!(state.read_calls, cut * 2 + 1);
            assert_eq!(state.write_calls, 0);
            assert!(state.output.is_empty());
        }
    }
}

#[test]
fn writes_retry_only_unwritten_suffix_and_stop_on_failure_or_zero() {
    for cut in 0..=7 {
        for terminal in [Step::Failed, Step::Progress(0)] {
            let mut writes: VecDeque<_> = (0..cut).flat_map(|_| [Step::Interrupted, Step::Progress(1)]).collect();
            writes.push_back(terminal);
            let mut state = Scripted { output: b"prior".to_vec(), writes, ..Default::default() };
            assert_eq!(stream::write_all(&mut Borrow(&mut state), b"request"), cut == 7);
            assert_eq!(&state.output[..5], b"prior");
            assert_eq!(&state.output[5..], &b"request"[..cut]);
            assert_eq!(state.write_calls, cut * 2 + usize::from(cut < 7));
            assert_eq!(state.read_calls, 0);
            assert_eq!(state.flush_calls, 0);
        }
    }
}

#[test]
fn empty_operations_make_no_native_call() {
    let mut state = Scripted::default();
    assert!(stream::read_exact(&mut Borrow(&mut state), &mut []));
    assert!(stream::write_all(&mut Borrow(&mut state), &[]));
    assert_eq!((state.read_calls, state.write_calls, state.flush_calls), (0, 0, 0));
}

#[test]
fn checked_adapter_composes_with_framing_at_every_failure_cut() {
    let payload = b"approved packet";
    let mut frame = (payload.len() as u32).to_be_bytes().to_vec();
    frame.extend_from_slice(payload);
    for cut in 0..=frame.len() {
        let mut writes: VecDeque<_> = (0..cut).flat_map(|_| [Step::Interrupted, Step::Progress(1)]).collect();
        writes.push_back(Step::Failed);
        let mut state = Scripted { output: b"prior".to_vec(), writes, flush_ok: true, ..Default::default() };
        let result = effects::write_frame(&mut Checked::new(Borrow(&mut state)), payload, 1024);
        assert_eq!(result.is_ok(), cut == frame.len());
        assert_eq!(&state.output[..5], b"prior");
        assert_eq!(&state.output[5..], &frame[..cut]);
        assert_eq!(state.flush_calls, usize::from(cut == frame.len()));
    }
    let mut state = Scripted { writes: [Step::Progress(4), Step::Progress(usize::MAX)].into(),
        flush_ok: false, ..Default::default() };
    assert!(effects::write_frame(&mut Checked::new(Borrow(&mut state)), payload, 1024).is_err());
    assert_eq!(state.output, frame);
    assert_eq!(state.flush_calls, 1);
}

#[test]
fn checked_frame_reader_uses_exact_native_input_without_writes() {
    let mut input = (7u32).to_be_bytes().to_vec();
    input.extend_from_slice(b"request");
    let reads = (0..input.len()).flat_map(|_| [Step::Interrupted, Step::Progress(1)]).collect();
    let mut state = Scripted { input, reads, ..Default::default() };
    let mut bytes = [0u8; 16];
    assert_eq!(effects::read_frame(&mut Checked::new(Borrow(&mut state)), &mut bytes, 16), Ok(7));
    assert_eq!(&bytes[..7], b"request");
    assert_eq!(state.cursor, 11);
    assert_eq!(state.write_calls, 0);
    assert_eq!(state.flush_calls, 0);
}
