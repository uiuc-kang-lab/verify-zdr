use confined_boundary::noise_nk::Primitives as _;
use confined_tee::noise::{Primitives, Secret};
use snow::resolvers::DefaultResolver;

const ORDER_OFFSET: u128 = 27_742_317_777_372_353_535_851_937_790_883_648_493;

fn clamped_scalar(index: u128) -> [u8; 32] {
    let mut scalar = [0; 32];
    scalar[..16].copy_from_slice(&(8 * index).to_le_bytes());
    scalar[31] = 0x40;
    scalar
}

#[test]
fn fixed_base_encoding_agrees_on_opposite_signs() {
    let mut primitives = Primitives::new(Box::new(DefaultResolver)).unwrap();
    let mut public = |i| primitives.public(&Secret::from_bytes(&clamped_scalar(i)));
    for i in [0, 1, ORDER_OFFSET / 2, ORDER_OFFSET / 2 + 1, ORDER_OFFSET - 1, ORDER_OFFSET] {
        let other = ORDER_OFFSET - i;
        assert_ne!(clamped_scalar(i), clamped_scalar(other));
        assert_eq!(public(i), public(other));
    }
    assert_ne!(public(0), public(1));
    assert_ne!(public(0), public(ORDER_OFFSET + 1));
}
