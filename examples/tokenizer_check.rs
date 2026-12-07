//! Development-only hexadecimal line protocol for tokenizer differential tests.
use confined_inference::tokenizer::{decode, encode, format_chat, scratch_capacity};
use std::io::{self, BufRead};

fn unhex(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0);
    s.as_bytes()
        .chunks_exact(2)
        .map(|p| u8::from_str_radix(std::str::from_utf8(p).unwrap(), 16).unwrap())
        .collect()
}
fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}
fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let parts: Vec<_> = line.split('\t').collect();
        match parts[0] {
            "encode" => {
                let text = String::from_utf8(unhex(parts[1])).unwrap();
                let capacity = scratch_capacity(text.len()).unwrap();
                let mut scratch = vec![0; capacity];
                let mut normalized = vec![0; capacity];
                let mut output = vec![0; capacity];
                let n = encode(&text, &mut output, &mut scratch, &mut normalized).unwrap();
                println!(
                    "{}",
                    output[..n]
                        .iter()
                        .map(|x| x.to_string())
                        .collect::<Vec<_>>()
                        .join(",")
                );
            }
            "decode" => {
                let ids: Vec<_> = parts[2]
                    .split(',')
                    .filter(|s| !s.is_empty())
                    .map(|s| s.parse::<u32>().unwrap())
                    .collect();
                let mut output = vec![0; ids.len() * 1024 + 4];
                let n = decode(&ids, &mut output, parts[1] == "1").unwrap();
                println!("{}", hex(&output[..n]));
            }
            "chat" => {
                let system = if parts[1] == "-" {
                    None
                } else {
                    Some(String::from_utf8(unhex(parts[1])).unwrap())
                };
                let user = String::from_utf8(unhex(parts[2])).unwrap();
                let mut output =
                    vec![0; system.as_ref().map_or(0, |s| s.len()) + user.len() + 1024];
                let n = format_chat(system.as_deref(), &user, &mut output).unwrap();
                println!("{}", hex(&output[..n]));
            }
            _ => panic!("unknown protocol operation"),
        }
    }
}
