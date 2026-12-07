//! Differential controls for boundary encodings and stale bytes after EOF.
mod fixed_utf8;

fn check(buffer: &[u8;136], len: usize) {
    let expected = std::str::from_utf8(&buffer[17..17+len]).is_ok();
    assert_eq!(fixed_utf8::valid(buffer, len), expected, "length {len}");
}

fn main() {
    let mut buffer = [0xff;136];
    for a in 0..=255 {
        buffer[17] = a;
        for b in 0..=255 {
            buffer[18] = b;
            check(&buffer, 2);
        }
    }
    // Every scalar completes at the last admitted byte. A premature end
    // must disregard the real continuation bytes still in the allocation.
    buffer[17..81].fill(0);
    for scalar in (0..=0x10ffff).filter_map(char::from_u32) {
        let mut encoded = [0;4];
        let bytes = scalar.encode_utf8(&mut encoded).as_bytes();
        let end = 81 - bytes.len();
        buffer[77..end].fill(0);
        buffer[end..81].copy_from_slice(bytes);
        for cut in end..=81 {
            check(&buffer, cut - 17);
        }
    }
    for len in 0..=64 {
        buffer.fill(0xff);
        buffer[17..17+len].fill(0);
        check(&buffer, len);
        for bad in 0..len {
            buffer[17+bad] = 0x80;
            check(&buffer, len);
            buffer[17+bad] = 0;
        }
    }
    println!("matched UTF-8 for every two-byte input, Unicode scalar, scalar truncation and stray-continuation position");
}
