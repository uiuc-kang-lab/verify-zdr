//! Check all native output lanes for the historical and verified decomposition scans.
mod decomposition_scan;
mod verified_decomposition_scan;

fn main() {
    let table = include_bytes!("../../models/tokenizer/decompositions.bin");
    let rows: Vec<[u32; 6]> = table.chunks_exact(24).map(|row| {
        std::array::from_fn(|i| u32::from_le_bytes(row[4*i..4*i+4].try_into().unwrap()))
    }).collect();
    assert!(rows.windows(2).all(|w| w[0][0] < w[1][0]));
    assert!(rows.iter().all(|r| char::from_u32(r[0]).is_some() && (1..=4).contains(&r[1])));
    assert!(verified_decomposition_scan::check_schema(table));
    let mut count = 0;
    // Include surrogate inputs and the INACTIVE value emitted by byte_slots.
    for cp in (0..=0x10ffff).chain(std::iter::once(u32::MAX)) {
        let mut expected = [cp, 0, 0, 0];
        let length = if (0xac00..0xd7a4).contains(&cp) {
            let s = cp - 0xac00;
            expected = [0x1100 + s / 588, 0x1161 + s % 588 / 28, 0x11a7 + s % 28, 0];
            if s % 28 == 0 { 2 } else { 3 }
        } else if let Ok(i) = rows.binary_search_by_key(&cp, |r| r[0]) {
            expected.copy_from_slice(&rows[i][2..6]);
            rows[i][1] as usize
        } else {
            1
        };
        let mut parts = [u32::MAX; 4];
        assert_eq!(decomposition_scan::scan(table, cp, &mut parts), length, "U+{cp:04X}");
        assert_eq!(parts, expected, "historical scan U+{cp:04X}");
        let mut checked = [0xa5a5_a5a5; 4];
        assert_eq!(verified_decomposition_scan::scan(table, cp, &mut checked), length, "U+{cp:04X}");
        assert_eq!(checked, expected, "verified scan U+{cp:04X}");
        count += 1;
    }
    assert_eq!(count, 0x110000 + 1);
    println!("both native scans matched length and all four lanes for {count} code points and sentinel inputs");
}
