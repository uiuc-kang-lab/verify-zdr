use socket_fragments::fragment_driver::{Cursor, Prediction};
use socket_fragments::literal_decoder::{Adapter, Book, ByteStop, LiteralRule, Row};
use socket_fragments::native_receipt::encode;
use socket_fragments::stopped_public_observer::{Item, Transfer};
use std::io::{self, BufRead};

fn token(first: bool, data: &[u8]) -> Item<Transfer> {
    let (kind,phase,source,destination)=if first {(1,0,1,0)} else {(0,1,0,1)};
    Item {token:Transfer {kind,phase,source,destination,bytes:data.to_vec()},terminal:false}
}

fn code(count: usize) -> u32 { (1<<22) | (1<<16) | count as u32 }

fn schedule(cut: usize) -> Vec<usize> {
    let mut counts=Vec::new();
    if cut>0 {counts.push(cut.min(4));}
    if cut>4 {counts.push(cut-4);}
    if cut<52 {counts.push(0);}
    counts
}

// Provision once for every supported canonical read history, independently of
// the particular socket's cut; only the published reference supplies literals.
fn table(first: &[u8], reference: &[u8]) -> Book {
    let mut book=Book {rows:Vec::new()};
    for cut in 0..=52 {
        let mut past=vec![token(true,first)];
        let mut cursor=Cursor::new();
        for count in schedule(cut) {
            let label=code(count);
            let Prediction::Returned(t)=cursor.on_return(reference,label) else {panic!("illegal table edge")};
            let prefix=past.iter().enumerate().map(|(i,x)|token(i==0,&x.token.bytes)).collect();
            past.push(token(false,&t.bytes));
            book.rows.push(Row{past:prefix,need:label,value:t});
        }
    }
    book
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|a|format!("{a:02x}")).collect()
}

fn output(word: &[Item<Transfer>]) -> String {
    word.iter().enumerate().map(|(i,x)|{
        assert!(!x.terminal);
        let t=&x.token;
        let expected=token(i==0,&t.bytes);
        assert_eq!(encode(t),encode(&expected.token));
        if t.bytes.is_empty() {"eof".to_owned()} else {hex(&t.bytes)}
    }).collect::<Vec<_>>().join("/")
}

fn unhex(x: &str) -> Vec<u8> {
    (0..x.len()).step_by(2).map(|i|u8::from_str_radix(&x[i..i+2],16).unwrap()).collect()
}

fn check(first: &[u8], second: &[u8], calls: &[usize]) {
    for (model,change) in [("exact",None),("fifth",Some(4)),("last",Some(51))] {
        let mut reference=second.to_vec();
        if let Some(i)=change {reference[i]^=1;}
        let book=table(first,&reference);
        let held=[token(true,first)];
        for take in 0..=calls.len() {
            let prefix=&calls[..take];
            let codes:Vec<_>=prefix.iter().map(|&n|Item{token:code(n),terminal:false}).collect();
            for (name,limit,at) in [("run",usize::MAX,0),("prior",1,0),("one_read",2,0),("byte",usize::MAX,3)] {
                let rule=ByteStop{limit,at,offset:0,byte:second[4]};
                let mut observed=vec![token(true,first)];
                let mut decoded=vec![token(true,first)];
                let mut pos=0;
                let mut mismatch=None;
                let mut cursor=Cursor::new();
                for (i,&n) in prefix.iter().enumerate() {
                    if !rule.decide(&observed) {
                        if mismatch.is_none() && second[pos..pos+n] != reference[pos..pos+n] {mismatch=Some(i);}
                        observed.push(token(false,&second[pos..pos+n]));
                    }
                    if !rule.decide(&decoded) {
                        let Prediction::Returned(item)=cursor.on_return(&reference,code(n)) else {panic!("illegal read")};
                        decoded.push(Item{token:item,terminal:false});
                    }
                    pos+=n;
                }
                let actual=Adapter{book:&book,prior:&held,rule:&rule}.rebuild(&codes);
                assert!(!actual.missing && !actual.terminal);
                assert_eq!(output(&actual.seen),output(&decoded));
                assert_eq!(actual.by_rule,rule.decide(&decoded));
                println!("{} {} {} {} {} {} {}",model,take,name,mismatch.map_or(-1,|i|i as isize),
                    output(&observed),output(&actual.seen),actual.by_rule as u8);
            }
        }
    }
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line=line.unwrap();
        let v:Vec<_>=line.split_whitespace().collect();
        let first=unhex(v[0]);let second=unhex(v[1]);
        let (mut pos,mut returns)=(0,Vec::new());
        for pair in v[2].split(',') {
            let (want,n)=pair.split_once('/').unwrap();
            let want=want.parse::<usize>().unwrap();let n=n.parse::<usize>().unwrap();
            assert_eq!(want,if pos<4 {4-pos} else {52-pos});
            assert!(want>0 && n<=want);returns.push(n);pos+=n;
        }
        assert_eq!(returns,schedule(pos));
        check(&first,&second,&returns);
    }
}
