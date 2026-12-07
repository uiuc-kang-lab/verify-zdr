use footprint::selector::{Extent, WindowEnd};

fn reported(rows: &[(u64, u8)], end: WindowEnd) -> Option<(u32, u32)> {
    let mut extent = Extent::new();
    for &(start, width) in rows {
        extent.observe(start, width);
    }
    extent.finish(end).map(|s| (s.body, s.ciphertext))
}

fn main() {
    use WindowEnd::{CopyReturned, Stopped};
    assert_eq!(reported(&[], CopyReturned), None);
    // Write the high end first. Repeated and overlapping writes leave it intact.
    let start = u64::MAX - 9;
    let minimum = [(start + 5, 5), (start, 8), (start, 8)];
    assert_eq!(reported(&minimum, CopyReturned), Some((0, 26)));
    assert_eq!(reported(&minimum, Stopped), None);
    assert_eq!(reported(&[(42, 9)], CopyReturned), None);

    let mut stores: Vec<_> = (0u64..61_440).step_by(16).map(|n| (n, 16)).collect();
    stores.push((61_440, 10));
    assert_eq!(reported(&stores, CopyReturned), Some((61_440, 61_466)));
    stores.push((61_450, 1));
    assert_eq!(reported(&stores, CopyReturned), None);
    println!("Six public length cases passed");
}
