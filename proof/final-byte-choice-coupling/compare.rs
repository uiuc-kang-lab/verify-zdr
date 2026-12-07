// Test harness for the erased verified comparison. Each arm has its own input file.
use last_byte_law::last_byte::{certify, Arm, Row};
use std::fs;
use std::io::{Cursor, Read};

fn number(input: &mut Cursor<Vec<u8>>) -> u64 {
    let mut bytes = [0u8; 8];
    input.read_exact(&mut bytes).expect("truncated comparison input");
    u64::from_le_bytes(bytes)
}
fn column(input: &mut Cursor<Vec<u8>>) -> Vec<u64> {
    let length = number(input);
    assert!(length <= 256, "oversize fixture column");
    (0..length).map(|_| number(input)).collect()
}
fn read_arm(file: &str) -> Arm {
    let mut input = Cursor::new(fs::read(file).expect("read input"));
    let common = column(&mut input);
    let count = number(&mut input);
    assert!(count <= 258);
    let rows = (0..count).map(|_| Row {word: column(&mut input), terminal: column(&mut input)}).collect();
    assert_eq!(input.position(), input.get_ref().len() as u64);
    Arm { common, rows }
}
fn main() {
    let files: Vec<String> = std::env::args().skip(1).collect();
    assert_eq!(files.len(), 2);
    println!("{}", certify(&read_arm(&files[0]), &read_arm(&files[1])));
}
