// Text boundary around the erased, verified port. One line is one completed
// controller operation. An acknowledgment precedes the next operation.
use peer_prefix::socket_prefix::{receipt, release_guards, Limit, Op, Port, AVAILABLE, EOF, HALF_CLOSE, READ, WRITE};
use std::io::{self, BufRead, Write};

fn hex(data: &[u8]) -> String {
    if data.is_empty() { return "-".to_owned(); }
    data.iter().map(|x| format!("{x:02x}")).collect()
}

fn decode(line: &str) -> Op {
    let fields: Vec<&str> = line.split_whitespace().collect();
    assert_eq!(fields.len(), 4);
    let lane = match fields[0] {"0" => false, "1" => true, _ => panic!("unknown lane")};
    let kind = match fields[1] {
        "read" => READ, "write" => WRITE, "available" => AVAILABLE,
        "halfclose" => HALF_CLOSE, "eof" => EOF, _ => panic!("unknown operation"),
    };
    let count: u32 = fields[3].parse().expect("bad count");
    let mut bytes = Vec::new();
    if fields[2] != "-" {
        assert!(fields[2].len() % 2 == 0 && fields[2].is_ascii());
        for p in (0..fields[2].len()).step_by(2) {
            bytes.push(u8::from_str_radix(&fields[2][p..p+2],16).expect("bad byte"));
        }
    }
    assert_eq!(!bytes.is_empty(), kind == READ || kind == WRITE);
    assert!(kind == AVAILABLE || count == 0);
    Op {lane,kind,bytes,count}
}

fn main() {
    let limit: usize = std::env::args().nth(1).expect("public stop limit").parse().unwrap();
    let mut port = Port::new(limit, Limit);
    let mut line = String::new();
    let input = io::stdin();
    let mut lines = input.lock();
    loop {
        let (items, by_rule, terminal) = port.observed();
        let (early, late) = release_guards(items);
        println!("{} {} {} {} {} {} {}", items.len(), u8::from(by_rule), u8::from(terminal),
                 hex(&receipt(items,false)), hex(&receipt(items,true)),u8::from(early),u8::from(late));
        io::stdout().flush().unwrap();
        if by_rule || terminal {break;}
        line.clear();
        if lines.read_line(&mut line).unwrap() == 0 {break;}
        assert!(port.offer(decode(&line)));
    }
}
