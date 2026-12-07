use std::io::{self, BufRead};
use full_socket::common_driver::Driver;
use full_socket::literal_decoder::{observe, Adapter, Book, ByteStop, LiteralRule, Outcome, Row};
use full_socket::native_receipt::encode;
use full_socket::online_prefix::Band;
use full_socket::reader_diagnostic::compare;
use full_socket::schedule_loss::Cause;
use full_socket::stopped_public_observer::{Item, Transfer};

fn transfer(bytes: Vec<u8>) -> Transfer {
    Transfer {kind: 0, phase: 1, source: 0, destination: 1, bytes}
}
fn item(bytes: &[u8]) -> Item<Transfer> {
    Item {token: transfer(bytes.to_vec()), terminal: false}
}
fn code(n: usize) -> u32 { encode(&transfer(vec![0; n])).unwrap() }
fn band(width: u32, child: usize, token: u32, present: bool, terminal: bool) -> Band {
    Band {width, child, token, present, terminal}
}
fn provision() -> (Driver, Book) {
    let done = band(1, 3, 0, false, false);
    let two = code(2);
    let mut phase = transfer(vec![0; 2]);
    phase.phase = 2;
    let mut route = transfer(vec![0; 2]);
    route.source = 1;
    route.destination = 0;
    let levels = vec![
        vec![band(7, 1, two, true, false), band(1, 2, code(4), true, false)],
        vec![band(1, 3, code(0), true, false), band(1, 3, two, true, false), done,
             band(1, 3, encode(&phase).unwrap(), true, false), band(1, 3, encode(&route).unwrap(), true, false),
             band(1, 3, two, true, true), band(1, 3, code(1), true, false)],
        vec![done], vec![done],
    ];
    let book = Book {rows: vec![
        Row {past: vec![], need: two, value: transfer(vec![0, 0])},
        Row {past: vec![item(&[0, 0])], need: two, value: transfer(vec![0, 49])},
        Row {past: vec![item(&[0, 0])], need: code(0), value: transfer(vec![])},
    ]};
    (Driver {levels, total: 8, bound: 7}, book)
}
fn codes(driver: &Driver, rank: u32) -> Vec<Item<u32>> {
    use full_socket::online_prefix::{Cursor, Turn};
    let mut cursor = Cursor {id: 0, width: driver.total, rank};
    let mut out = Vec::new();
    for _ in 0..3 {
        let (step, _) = cursor.advance(&driver.levels, false);
        match step { Turn::Item(x) => out.push(x), Turn::End(_) => break }
    }
    out
}
fn hex(bytes: &[u8]) -> String {
    if bytes.is_empty() {return "eof".to_string();}
    bytes.iter().map(|b|format!("{b:02x}")).collect()
}
fn parse(value: &str) -> Vec<u8> {
    if value == "eof" {return vec![];}
    (0..value.len()).step_by(2).map(|i|u8::from_str_radix(&value[i..i+2], 16).unwrap()).collect()
}
fn vote(items: &[Item<Transfer>], missing: bool) -> bool {
    missing || items.last().is_some_and(|x| x.token.bytes.is_empty()
        || x.token.bytes.last()==Some(&0x31))
}
fn main() {
    let (driver,book) = provision();
    for line in io::stdin().lock().lines() {
        let line=line.unwrap();
        let mut fields=line.split_whitespace();
        let rank: u32=fields.next().unwrap().parse().unwrap();
        let limit=fields.next().unwrap().parse().unwrap();
        let native: Vec<_>=fields.map(|s|item(&parse(s))).collect();
        let rule=ByteStop {limit, at:usize::MAX, offset:0, byte:0};
        let model=codes(&driver,rank);
        let data=match observe(&driver,&book,&[],&rule,rank,&[false;3]) {
            Outcome::Answer(d,_)=>d, Outcome::Rejected(_)=>panic!("eight equally sized ranks"),
        };
        let actual_len=limit.min(native.len());
        let adapter=Adapter {book:&book,prior:&[],rule:&rule};
        let mut diagnostic=String::from("aligned");
        for i in 0..model.len().max(native.len()) {
            if rule.decide(&native[..i.min(native.len())]) {break;}
            let offer=adapter.rebuild(&model[..(i+1).min(model.len())]);
            let value=if offer.missing {None} else {offer.seen.last().map(|x|&x.token)};
            if let Some(c)=compare(false,native.get(i),model.get(i),value) {
                let name=match c {Cause::MissingReturn=>"missing", Cause::ExtraReturn=>"extra",
                                  Cause::Label=>"label", Cause::Payload=>"payload"};
                diagnostic=format!("{i}:{name}");
                break;
            }
        }
        let from_native=vote(&native[..actual_len],false);
        let from_sim=vote(&data.seen,data.missing);
        let seen=data.seen.iter().map(|x|hex(&x.token.bytes)).collect::<Vec<_>>().join(",");
        println!("{diagnostic} {} {} {} {} {}", from_native as u8,from_sim as u8,
                 data.by_rule as u8,data.missing as u8,if seen.is_empty(){"-"}else{&seen});
    }
}
