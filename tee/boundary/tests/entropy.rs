use confined_boundary::entropy::{self, Chunk, Source};
use std::collections::VecDeque;

struct Bytes(Vec<u8>);
impl Chunk for Bytes { fn bytes(&self) -> &[u8] { &self.0 } }
#[derive(Default)]
struct Replies { replies: VecDeque<Option<Vec<u8>>>, calls: usize, wiped: Vec<Vec<u8>>, output_wipes: usize }
impl Source for Replies {
    type Chunk = Bytes;
    fn request(&mut self) -> Option<Bytes> {
        self.calls += 1;
        self.replies.pop_front().expect("unexpected extra NSM request").map(Bytes)
    }
    fn wipe_chunk(&mut self, chunk: &mut Bytes) {
        chunk.0.fill(0);
        self.wiped.push(chunk.0.clone());
    }
    fn wipe_output(&mut self, output: &mut [u8]) { output.fill(0); self.output_wipes += 1; }
}

#[test]
fn copies_exact_chunk_prefix_and_wipes_all_chunks_including_unused_suffix() {
    let mut source = Replies { replies: [Some(vec![1, 2]), Some(vec![3, 4, 5, 6, 7])].into(), ..Default::default() };
    let mut output = [0xa5; 5];
    let mut failed = false;
    assert!(entropy::fill(&mut source, &mut failed, &mut output));
    assert_eq!(output, [1, 2, 3, 4, 5]);
    assert!(!failed);
    assert_eq!(source.calls, 2);
    assert_eq!(source.wiped, vec![vec![0; 2], vec![0; 5]]);
    assert_eq!(source.output_wipes, 0);
}

#[test]
fn empty_and_error_replies_clear_all_prior_output_and_poison() {
    for terminal in [None, Some(vec![])] {
        for cut in 0..5 {
            let mut replies: VecDeque<_> = (0..cut).map(|i| Some(vec![i as u8 + 1])).collect();
            replies.push_back(terminal.clone());
            let mut source = Replies { replies, ..Default::default() };
            let mut output = [0xa5; 5];
            let mut failed = false;
            assert!(!entropy::fill(&mut source, &mut failed, &mut output));
            assert!(failed);
            assert_eq!(output, [0; 5]);
            assert_eq!(source.calls, cut + 1);
            assert_eq!(source.wiped.len(), cut + usize::from(terminal.is_some()));
            assert!(source.wiped.iter().all(|chunk| chunk.iter().all(|byte| *byte == 0)));
            assert_eq!(source.output_wipes, 1);
        }
    }
}

#[test]
fn poisoned_source_never_requests_again_and_clears_each_destination() {
    let mut source = Replies { replies: [None].into(), ..Default::default() };
    let mut failed = false;
    assert!(!entropy::fill(&mut source, &mut failed, &mut [0xa5; 2]));
    for len in 0..5 {
        let mut output = vec![0xa5; len];
        assert!(!entropy::fill(&mut source, &mut failed, &mut output));
        assert_eq!(output, vec![0; len]);
        assert!(failed);
        assert_eq!(source.calls, 1);
    }
    assert_eq!(source.output_wipes, 6);
}

#[test]
fn unpoisoned_empty_destination_succeeds_without_consuming_entropy() {
    let mut source = Replies::default();
    let mut failed = false;
    assert!(entropy::fill(&mut source, &mut failed, &mut []));
    assert!(!failed);
    assert_eq!((source.calls, source.output_wipes, source.wiped.len()), (0, 0, 0));
}

#[test]
fn externally_poisoned_state_fails_without_request_even_for_empty_output() {
    let mut source = Replies::default();
    let mut failed = true;
    assert!(!entropy::fill(&mut source, &mut failed, &mut []));
    assert!(failed);
    assert_eq!((source.calls, source.output_wipes), (0, 1));
}
