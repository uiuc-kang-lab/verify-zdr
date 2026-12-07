use confined_inference::{cache::KvCache, layout::plan, session::{Session, SessionError}};

#[test]
fn output_prefix_is_not_capacity() {
    let mut cells = [0xdeadbeef; 8];
    let mut s = Session::new(&mut cells);
    assert_eq!(s.read(0), Err(SessionError::Inactive));
    assert_eq!(s.append(42), Err(SessionError::Inactive));
    s.begin();
    assert_eq!(s.read(0), Err(SessionError::Uninitialized));
    s.append_record(&[4, 2]).unwrap();
    assert_eq!(s.read(0), Ok(4));
    assert_eq!(s.read(1), Ok(2));
    for i in [2, 7, 8, usize::MAX] {
        assert_eq!(s.read(i), Err(SessionError::Uninitialized));
    }
    s.finish();
    assert_eq!(s.read(0), Err(SessionError::Inactive));
    drop(s);
    assert_eq!(cells, [0; 8]);
}

#[test]
fn restart_revokes_old_records() {
    let mut cells = [u32::MAX; 9];
    let mut c = KvCache::new(&mut cells, 4).unwrap();
    c.begin();
    c.append(&[1, 2, 3, 4]).unwrap();
    c.append(&[5, 6, 7, 8]).unwrap();
    c.begin();
    assert_eq!(c.read(0, 0), Err(SessionError::Uninitialized));
    assert_eq!(c.read(1, 3), Err(SessionError::Uninitialized));
    c.append(&[10, 20, 30, 40]).unwrap();
    assert_eq!(c.read(0, 3), Ok(40));
    assert_eq!(c.read(1, 0), Err(SessionError::Uninitialized));
    c.finish();
    drop(c);
    assert_eq!(cells, [0; 9]);
}

#[test]
fn records_are_atomic_and_tail_is_unreadable() {
    let mut cells = [123; 5];
    let mut c = KvCache::new(&mut cells, 3).unwrap();
    c.begin();
    assert_eq!(c.append(&[8, 9]), Err(SessionError::InvalidRecord));
    assert!(c.read(0, 0).is_err());
    c.append(&[1, 2, 3]).unwrap();
    assert_eq!(c.append(&[4, 5, 6]), Err(SessionError::Full));
    assert_eq!(c.read(0, 2), Ok(3));
    assert!(c.read(1, 0).is_err());
    assert!(c.read(0, 3).is_err());
    assert!(c.read(usize::MAX, 2).is_err());
    c.finish();
    drop(c);
    assert_eq!(cells, [0; 5]);
}

#[test]
fn zero_capacity_and_invalid_width() {
    assert!(KvCache::new(&mut [], 0).is_err());
    let mut c = KvCache::new(&mut [], 2).unwrap();
    c.begin();
    assert_eq!(c.append(&[1, 2]), Err(SessionError::Full));
    assert!(c.read(0, 0).is_err());
    c.finish();
    c.finish();
}

#[test]
fn records_preserve_float_bits() {
    let words = [0x7fc01234, 0x80000000, 0x7f800000, 1];
    let mut cells = [0; 4];
    let mut c = KvCache::new(&mut cells, 4).unwrap();
    c.begin(); c.append(&words).unwrap();
    for (i, word) in words.iter().enumerate() { assert_eq!(c.read(0, i), Ok(*word)); }
    c.finish();
}

#[test]
fn two_histories_same_current_request() {
    for width in 1..8 {
        let mut a = [0xaaaaaaaa; 31];
        let mut b = [0x55555555; 31];
        let mut left = KvCache::new(&mut a, width).unwrap();
        let mut right = KvCache::new(&mut b, width).unwrap();
        left.begin(); left.append(&vec![123; width]).unwrap();
        left.begin(); right.begin();
        for position in 0..(31 / width) {
            let row: Vec<u32> = (0..width).map(|i| (position * 100 + i) as u32).collect();
            assert_eq!(left.append(&row), right.append(&row));
            for p in 0..=31 / width {
                for ch in 0..=width { assert_eq!(left.read(p, ch), right.read(p, ch)); }
            }
        }
        left.finish(); right.finish();
        drop(left); drop(right);
        assert_eq!(a, [0; 31]); assert_eq!(b, [0; 31]);
    }
}

#[test]
fn memory_plan_exact_budget_and_disjoint_regions() {
    let p = plan(8, 12, 4, 32, 528).unwrap();
    assert_eq!((p.cache_words, p.output_start, p.scratch_start, p.total_words, p.total_bytes),
        (96, 96, 100, 132, 528));
    assert!(plan(8, 12, 4, 32, 527).is_none());
    assert_eq!(plan(0, usize::MAX, 0, 0, 0).unwrap().total_bytes, 0);
}

#[test]
fn memory_plan_overflow_at_every_stage() {
    let max = usize::MAX;
    for (records, width, output, scratch) in [
        (max, 2, 0, 0), (max, 1, 1, 0), (0, 1, max, 1), (max / 4 + 1, 1, 0, 0),
    ] { assert!(plan(records, width, output, scratch, max).is_none()); }
    assert_eq!(plan(max / 4, 1, 0, 0, max).unwrap().total_bytes, (max / 4) * 4);
}

#[test]
fn rejected_request_clears_outputs_and_cache() {
    let mut cache_cells = [99; 12];
    let mut output_cells = [88; 8];
    let mut cache = KvCache::new(&mut cache_cells, 4).unwrap();
    let mut output = Session::new(&mut output_cells);
    cache.begin(); output.begin();
    cache.append(&[1, 2, 3, 4]).unwrap(); output.append(42).unwrap();
    assert!(cache.append(&[1]).is_err());
    // The request owner must explicitly finalize both regions on rejection.
    cache.finish(); output.finish();
    drop(cache); drop(output);
    assert_eq!(cache_cells, [0; 12]); assert_eq!(output_cells, [0; 8]);
}
