use confined_inference::{
    layered_cache::LayeredCache,
    request_isolation::{self, Command, Observation},
    session::Session,
};

#[test]
fn decoder_reset_clears_cache_and_every_activation_bit_pattern() {
    let mut backing = [u32::MAX; 8];
    let mut cache = LayeredCache::new(&mut backing, 2, 2, 2).unwrap();
    cache.begin();
    cache.append(0, &[0x1234, 0x5678]).unwrap();
    let patterns = [0x8000_0000, 0x7fc0_1234, 0x7f80_0000, 0xff80_0000, 1];
    let mut buffers: Vec<Vec<f32>> = (0..10)
        .map(|i| {
            (0..i + 1)
                .map(|j| f32::from_bits(patterns[(i + j) % patterns.len()]))
                .collect()
        })
        .collect();
    let [x, norm, q, k, v, attention, projected, gate, up, scores] = buffers.as_mut_slice() else {
        unreachable!()
    };
    request_isolation::reset_decoder_state(
        &mut cache, x, norm, q, k, v, attention, projected, gate, up, scores,
    );
    assert_eq!(cache.position(), 0);
    assert_eq!(cache.next_layer(), 0);
    assert!(cache.record(0, 0).is_err());
    for (i, buffer) in buffers.iter().enumerate() {
        assert_eq!(buffer.len(), i + 1);
        assert!(buffer.iter().all(|x| x.to_bits() == 0), "buffer {i}");
    }
    // begin() after finish() leaves an active empty cache: first append works.
    cache.append(0, &[42, 43]).unwrap();
    assert_eq!(cache.record(0, 0).unwrap(), [42, 43]);
    cache.finish();
    drop(cache);
    assert_eq!(backing, [0; 8]);
}

#[test]
fn paired_storage_trace_rejects_stale_reads_and_preserves_current_records() {
    let mut left_words = [0x1111; 4];
    let mut right_words = [0x9999; 4];
    let commands = [
        Command::Read(0),
        Command::Append(42),
        Command::Read(0),
        Command::Read(usize::MAX),
        Command::Finish,
        Command::Append(99),
        Command::Read(0),
        Command::Begin,
        Command::Append(1),
        Command::Append(2),
        Command::Append(3),
        Command::Append(4),
        Command::Append(5),
        Command::Read(3),
        Command::Begin,
        Command::Read(0),
    ];
    let mut left_observations = [Observation::Silent; 16];
    let mut right_observations = [Observation::Word(123); 16];
    {
        let mut left = Session::new(&mut left_words);
        let mut right = Session::new(&mut right_words);
        // Histories and active states differ before the paired fresh request.
        left.begin();
        left.append(876).unwrap();
        request_isolation::replay_sessions(
            &mut left,
            &mut right,
            &commands,
            &mut left_observations,
            &mut right_observations,
        );
    }
    use Observation::{Accepted, Rejected, Silent, Word};
    assert_eq!(
        left_observations,
        [
            Rejected,
            Accepted,
            Word(42),
            Rejected,
            Silent,
            Rejected,
            Rejected,
            Silent,
            Accepted,
            Accepted,
            Accepted,
            Accepted,
            Rejected,
            Word(4),
            Silent,
            Rejected
        ]
    );
    assert_eq!(left_observations, right_observations);
    assert_eq!(left_words, [0; 4]);
    assert_eq!(right_words, [0; 4]);

    left_words.fill(0x1111);
    right_words.fill(0x9999);
    let mut left = LayeredCache::new(&mut left_words, 2, 1, 2).unwrap();
    let mut right = LayeredCache::new(&mut right_words, 2, 1, 2).unwrap();
    left.begin();
    left.append(0, &[7, 8]).unwrap();
    request_isolation::begin_cache_pair(&mut left, &mut right);
    assert_eq!(
        request_isolation::record_cache_pair(&left, &right, 0, 0),
        (None, None)
    );
    assert_eq!(
        request_isolation::append_cache_pair(&mut left, &mut right, 1, &[99, 100]),
        (Rejected, Rejected)
    );
    assert_eq!(
        request_isolation::append_cache_pair(&mut left, &mut right, 0, &[42, 43]),
        (Accepted, Accepted)
    );
    assert_eq!(
        request_isolation::record_cache_pair(&left, &right, 0, 0),
        (Some(&[42, 43][..]), Some(&[42, 43][..]))
    );
    assert_eq!(
        request_isolation::read_cache_pair(&left, &right, 0, 0, 1),
        (Word(43), Word(43))
    );
    assert_eq!(
        request_isolation::record_cache_pair(&left, &right, 1, 0),
        (None, None)
    );
    request_isolation::finish_cache_pair(&mut left, &mut right);
    assert_eq!(
        request_isolation::record_cache_pair(&left, &right, 0, 0),
        (None, None)
    );
    drop((left, right));
    assert_eq!(left_words, [0; 4]);
    assert_eq!(right_words, [0; 4]);
}
