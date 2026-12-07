// Generate bytes with exactly the verified stock submission and padded codec.
use stock_operands::{stock, Direction};
use std::{env, fs, path::Path};

fn main() {
    let args: Vec<String> = env::args().collect();
    let directory = Path::new(&args[1]);
    let mut request = vec![1u8];
    request.extend_from_slice(&[0; 8]);
    request.extend_from_slice(b"ZNR1");
    request.extend_from_slice(&8u32.to_be_bytes());
    request.extend_from_slice(b"What is 2 + 2?");
    let mut response = vec![2u8];
    response.extend_from_slice(&[0; 9]);
    response.extend_from_slice(args[2].as_bytes());
    for (direction, cap, record, role) in [
        (Direction::Initiator, 16392, request, "request"),
        (Direction::Responder, 61440, response, "response"),
    ] {
        let (real, alternate) = stock::submit(direction, cap, &record);
        assert_ne!(real, alternate);
        fs::write(directory.join(format!("{role}.real")), real).unwrap();
        fs::write(directory.join(format!("{role}.alternate")), alternate).unwrap();
    }
}
