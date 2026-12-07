
thread_local! {
    static MARKS: std::cell::Cell<[Option<Instant>; 4]> = const { std::cell::Cell::new([None; 4]) };
}

fn mark(index: usize, time: Instant) {
    MARKS.with(|cell| {
        let mut marks = cell.get();
        marks[index] = Some(time);
        cell.set(marks);
    });
}

pub(super) fn report() -> [u8; 32] {
    let mut report = [0xff; 32];
    let marks = MARKS.with(|cell| cell.get());
    if let Some(anchor) = marks[0] {
        for (chunk, mark) in report.chunks_exact_mut(8).zip(marks) {
            if let Some(time) = mark {
                if let Ok(ns) = u64::try_from(time.duration_since(anchor).as_nanos()) {
                    chunk.copy_from_slice(&ns.to_be_bytes());
                }
            }
        }
    }
    report
}
