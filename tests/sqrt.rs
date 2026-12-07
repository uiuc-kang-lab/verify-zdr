use confined_inference::sqrt::sqrtf;

#[test]
fn square_root_matches_hardware_on_boundaries_and_generated_words() {
    let edges = [0u32, 0x8000_0000, 1, 0x007f_ffff, 0x0080_0000, 0x3f7f_ffff,
        0x3f80_0000, 0x3f80_0001, 0x4000_0000, 0x7f7f_ffff, 0x7f80_0000,
        0xff80_0000, 0x7f80_0001, 0xffc0_0042, 0xbf80_0000];
    let check = |bits| {
        let x = f32::from_bits(bits);
        let expected = x.sqrt();
        let actual = sqrtf(x);
        if expected.is_nan() { assert!(actual.is_nan(), "{bits:08x}"); }
        else { assert_eq!(actual.to_bits(), expected.to_bits(), "{bits:08x}"); }
    };
    for bits in edges { check(bits); }
    let mut state = 0x1234_abcd_u32;
    for _ in 0..1_000_000 {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        check(state);
    }
}
