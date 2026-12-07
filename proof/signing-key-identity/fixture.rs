use std::io::{self, Read, Write};
use signing_keys::online_signing_adapter::Normalizer;
use signing_keys::signing_key_identity::Keys;

fn main() {
    let mut data = Vec::new();
    io::stdin().read_to_end(&mut data).unwrap();
    let mut output = io::BufWriter::new(io::stdout().lock());
    let mut cursor = &data[..];
    while !cursor.is_empty() {
        let (head, tail) = cursor.split_at(4);
        let size = u32::from_be_bytes(head.try_into().unwrap()) as usize;
        let (key, rest) = tail.split_at(size);
        let normalized = Keys.normalize(key);
        output.write_all(&(normalized.len() as u32).to_be_bytes()).unwrap();
        output.write_all(&normalized).unwrap();
        cursor = rest;
    }
    output.flush().unwrap();
}
