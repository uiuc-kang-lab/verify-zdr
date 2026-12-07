use confined_inference::{cache::KvCache, layered_cache::LayeredCache, session::{Session, SessionError}};

#[test]
fn constructor_enforces_exact_checked_budget() {
    for (layers, capacity, width, length) in [
        (0, 1, 1, 0), (1, 0, 1, 0), (1, 1, 0, 0),
        (2, 3, 4, 23), (2, 3, 4, 25),
        (usize::MAX, 2, 1, 0), (1, usize::MAX, 2, 0),
    ] {
        let mut cells = vec![0; length];
        assert!(matches!(LayeredCache::new(&mut cells, layers, capacity, width),
            Err(SessionError::InvalidRecord)));
    }
    let mut cells = [0xdead_beef; 24];
    let cache = LayeredCache::new(&mut cells, 2, 3, 4).unwrap();
    assert_eq!(cache.capacity(), 3);
    assert_eq!(cache.position(), 0);
    assert_eq!(cache.next_layer(), 0);
    assert_eq!(cache.read(0, 0, 0), Err(SessionError::Inactive));
}

#[test]
fn layers_publish_atomically_and_in_order() {
    let mut cells = [u32::MAX; 24];
    let mut cache = LayeredCache::new(&mut cells, 3, 2, 4).unwrap();
    assert_eq!(cache.append(0, &[1, 2, 3, 4]), Err(SessionError::Inactive));
    cache.begin();
    assert_eq!(cache.append(1, &[1, 2, 3, 4]), Err(SessionError::InvalidRecord));
    assert_eq!(cache.append(0, &[1, 2, 3]), Err(SessionError::InvalidRecord));
    assert_eq!(cache.position(), 0);
    assert_eq!(cache.next_layer(), 0);
    assert_eq!(cache.read(0, 0, 0), Err(SessionError::Uninitialized));
    for position in 0..2 {
        for layer in 0..3 {
            let record = [100 * position as u32 + 10 * layer as u32; 4];
            cache.append(layer, &record).unwrap();
            for past_position in 0..=position {
                for past_layer in 0..3 {
                    let result = cache.read(past_layer, past_position, 3);
                    if past_position < position || past_layer <= layer {
                        assert_eq!(result, Ok(100 * past_position as u32 + 10 * past_layer as u32));
                    } else {
                        assert_eq!(result, Err(SessionError::Uninitialized));
                    }
                }
            }
            assert_eq!(cache.position(), position + usize::from(layer == 2));
            assert_eq!(cache.next_layer(), (layer + 1) % 3);
        }
    }
    assert_eq!(cache.append(0, &[9; 4]), Err(SessionError::Full));
    assert_eq!(cache.position(), 2);
    assert_eq!(cache.next_layer(), 0);
    for (layer, position, channel) in [(3, 0, 0), (0, 2, 0), (0, 0, 4),
        (usize::MAX, 0, 0), (0, usize::MAX, 0), (0, 0, usize::MAX)] {
        assert!(cache.read(layer, position, channel).is_err());
    }
}

#[test]
fn begin_revokes_partial_and_complete_previous_requests() {
    let mut cells = [0xdead_beef; 24];
    let mut cache = LayeredCache::new(&mut cells, 3, 2, 4).unwrap();
    cache.begin();
    for layer in [0, 1, 2, 0, 1] { cache.append(layer, &[0xfeed_face; 4]).unwrap(); }
    assert_eq!(cache.read(1, 1, 3), Ok(0xfeed_face));
    cache.begin();
    for position in 0..2 {
        for layer in 0..3 {
            for channel in 0..4 {
                assert_eq!(cache.read(layer, position, channel), Err(SessionError::Uninitialized));
            }
        }
    }
    cache.append(0, &[1, 2, 3, 4]).unwrap();
    assert_eq!(cache.read(0, 0, 3), Ok(4));
    assert_eq!(cache.read(1, 0, 0), Err(SessionError::Uninitialized));
    assert_eq!(cache.read(0, 1, 0), Err(SessionError::Uninitialized));
    cache.finish();
    assert_eq!(cache.position(), 0);
    assert_eq!(cache.next_layer(), 0);
    assert_eq!(cache.read(0, 0, 3), Err(SessionError::Inactive));
    cache.finish();
    drop(cache);
    assert_eq!(cells, [0; 24]);
}

#[test]
fn finish_clears_never_written_capacity() {
    let mut cells = [0xdead_beef; 24];
    let mut cache = LayeredCache::new(&mut cells, 3, 2, 4).unwrap();
    cache.finish();
    drop(cache);
    assert_eq!(cells, [0; 24]);
}

/// Exercise arbitrary request restarts, malformed records, and out-of-order writes
/// against a separate current-request history, including extreme read indexes.
#[test]
fn randomized_operations_never_expose_old_history() {
    for (layers, capacity, width) in [(1, 1, 1), (2, 3, 4), (5, 4, 7)] {
        let mut cells = vec![0xdead_beef; layers * capacity * width];
        let mut cache = LayeredCache::new(&mut cells, layers, capacity, width).unwrap();
        let mut history: Vec<Vec<u32>> = Vec::new();
        let mut active = false;
        let mut seed = 0x3719_ad29_u32;
        for step in 0..2_000 {
            seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            match seed % 13 {
                0 => { cache.begin(); history.clear(); active = true; }
                1 => { cache.finish(); history.clear(); active = false; }
                _ => {
                    let expected_layer = history.len() % layers;
                    let layer = if seed % 5 == 0 { layers } else { expected_layer };
                    let length = if seed % 7 == 0 { width - 1 } else { width };
                    let record: Vec<u32> = (0..length).map(|i| step * 100 + i as u32).collect();
                    let should_succeed = active && history.len() < layers * capacity
                        && layer == expected_layer && length == width;
                    assert_eq!(cache.append(layer, &record).is_ok(), should_succeed);
                    if should_succeed { history.push(record); }
                }
            }
            assert_eq!(cache.position(), history.len() / layers);
            assert_eq!(cache.next_layer(), history.len() % layers);
            for position in 0..=capacity {
                for layer in 0..=layers {
                    let record = position * layers + layer;
                    let expected_record = if active && position < capacity && layer < layers
                        && record < history.len() {
                        Some(history[record].as_slice())
                    } else { None };
                    assert_eq!(cache.record(layer, position).ok(), expected_record);
                    for channel in 0..=width {
                        let record = position * layers + layer;
                        let expected = if active && position < capacity && layer < layers
                            && channel < width && record < history.len() {
                            Some(history[record][channel])
                        } else { None };
                        assert_eq!(cache.read(layer, position, channel).ok(), expected);
                    }
                }
            }
            assert!(cache.read(0, usize::MAX, 0).is_err());
        }
        cache.finish();
        drop(cache);
        assert!(cells.iter().all(|word| *word == 0));
    }
}

#[test]
fn session_views_require_initialized_current_request_ranges() {
    let mut cells = [0xdead_beef; 9];
    let mut session = Session::new(&mut cells);
    assert_eq!(session.initialized_range(0, 0), Err(SessionError::Inactive));
    session.begin();
    assert_eq!(session.initialized_range(0, 0).unwrap(), &[]);
    assert_eq!(session.initialized_range(0, 1), Err(SessionError::Uninitialized));
    session.append_record(&[10, 20, 30, 40]).unwrap();
    let middle = session.initialized_range(1, 2).unwrap();
    let all = session.initialized_range(0, 4).unwrap();
    assert_eq!(middle, &[20, 30]);
    assert_eq!(all, &[10, 20, 30, 40]);
    assert_eq!(session.initialized_range(4, 0).unwrap(), &[]);
    for (start, count) in [(0, 5), (3, 2), (5, 0), (usize::MAX, 1),
        (1, usize::MAX), (usize::MAX, 0), (0, usize::MAX)] {
        assert_eq!(session.initialized_range(start, count), Err(SessionError::Uninitialized));
    }
    session.begin();
    assert_eq!(session.initialized_range(0, 1), Err(SessionError::Uninitialized));
    session.append(99).unwrap();
    assert_eq!(session.initialized_range(0, 1).unwrap(), &[99]);
    assert_eq!(session.initialized_range(0, 2), Err(SessionError::Uninitialized));
    session.finish();
    assert_eq!(session.initialized_range(0, 1), Err(SessionError::Inactive));
    drop(session);
    assert_eq!(cells, [0; 9]);
}

#[test]
fn cache_record_views_never_include_unused_tail_or_previous_request() {
    let mut cells = [0xdead_beef; 9];
    let mut cache = KvCache::new(&mut cells, 4).unwrap();
    assert_eq!(cache.record(0), Err(SessionError::Inactive));
    cache.begin();
    assert_eq!(cache.record(0), Err(SessionError::Uninitialized));
    cache.append(&[1, 2, 3, 4]).unwrap();
    cache.append(&[5, 6, 7, 8]).unwrap();
    assert_eq!(cache.record(0).unwrap(), &[1, 2, 3, 4]);
    assert_eq!(cache.record(1).unwrap(), &[5, 6, 7, 8]);
    assert_eq!(cache.record(2), Err(SessionError::Uninitialized));
    assert_eq!(cache.record(usize::MAX), Err(SessionError::Uninitialized));
    cache.begin();
    cache.append(&[11, 12, 13, 14]).unwrap();
    assert_eq!(cache.record(0).unwrap(), &[11, 12, 13, 14]);
    assert_eq!(cache.record(1), Err(SessionError::Uninitialized));
    cache.finish();
    assert_eq!(cache.record(0), Err(SessionError::Inactive));
    drop(cache);
    assert_eq!(cells, [0; 9]);
}

#[test]
fn layered_record_views_are_exact_and_revoke_on_restart() {
    let mut cells = [0xdead_beef; 24];
    let mut cache = LayeredCache::new(&mut cells, 3, 2, 4).unwrap();
    assert_eq!(cache.record(0, 0), Err(SessionError::Inactive));
    cache.begin();
    for (layer, expected) in [(0, [1, 2, 3, 4]), (1, [5, 6, 7, 8])] {
        cache.append(layer, &expected).unwrap();
        assert_eq!(cache.record(layer, 0).unwrap(), &expected);
        assert_eq!(cache.record(layer + 1, 0), Err(SessionError::Uninitialized));
    }
    let first = cache.record(0, 0).unwrap();
    let second = cache.record(1, 0).unwrap();
    assert_eq!(first, &[1, 2, 3, 4]);
    assert_eq!(second, &[5, 6, 7, 8]);
    assert_eq!(cache.record(0, 1), Err(SessionError::Uninitialized));
    assert!(cache.record(3, 0).is_err());
    assert!(cache.record(0, 2).is_err());
    assert!(cache.record(usize::MAX, 0).is_err());
    assert!(cache.record(0, usize::MAX).is_err());
    cache.begin();
    assert_eq!(cache.record(0, 0), Err(SessionError::Uninitialized));
    cache.append(0, &[9, 10, 11, 12]).unwrap();
    assert_eq!(cache.record(0, 0).unwrap(), &[9, 10, 11, 12]);
    assert_eq!(cache.record(1, 0), Err(SessionError::Uninitialized));
    cache.finish();
    assert_eq!(cache.record(0, 0), Err(SessionError::Inactive));
    drop(cache);
    assert_eq!(cells, [0; 24]);
}
