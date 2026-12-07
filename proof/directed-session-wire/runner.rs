// Host adapter for the verified append_frame. Each input line is one payload.
fn main() {
    use std::io::{self, BufRead};
    let mut payloads = Vec::new();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        assert!(!line.is_empty() && line.len()%2 == 0);
        let data: Vec<u8> = line.as_bytes().chunks_exact(2).map(|pair| {
            u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap()
        }).collect();
        payloads.push(data);
    }
    let mut to_service = Vec::new();
    let mut to_client = Vec::new();
    assert!(payloads.len()<=7 && payloads.iter().all(|body| !body.is_empty() && body.len()<=u32::MAX as usize));
    emit_ordered(&payloads, 0, true, &mut to_service, &mut to_client);
    for stream in [to_service, to_client] {
        let line: String = stream.iter().map(|b| format!("{b:02x}")).collect();
        println!("{line}");
    }
}
