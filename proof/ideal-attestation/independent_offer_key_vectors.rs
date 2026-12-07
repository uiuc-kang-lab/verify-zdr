use confined_boundary::offer::{self, Offer};
use independent_offer_key::public_equal;

fn main() {
    let announced = [0x73; 32];
    let other = [0x37; 32];
    let evidence = [1u8, 2];
    let formed = Offer {
        key: announced, deployment: [[0; 32]; 4], evidence: &evidence,
        max_request: 100, max_response: 100,
    };
    let mut bytes = vec![0; offer::HEADER + evidence.len()];
    assert!(offer::encode(&mut bytes, formed));
    assert!(public_equal(&announced, &bytes));
    assert!(!public_equal(&other, &bytes));
    assert!(!public_equal(&announced[..31], &bytes));
    assert!(!public_equal(&announced, &bytes[..35]));
    bytes[4] ^= 1;
    assert!(!public_equal(&announced, &bytes));
    bytes[4] ^= 1;
    bytes[0] ^= 1;
    assert!(!public_equal(&announced, &bytes));
    println!("6 public ZTO1 field comparisons");
}
