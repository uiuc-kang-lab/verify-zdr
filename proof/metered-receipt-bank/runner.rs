use confined_boundary::effects::Hash;
use confined_boundary::metered_receipt_bank::{Address, Bank, Input, Reply};
use confined_boundary::receipt_bank_history::{batch, Outcome, Request};
use std::io::{self, BufRead, Write};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

static HASHES: AtomicUsize = AtomicUsize::new(0);
static INPUT_BYTES: AtomicUsize = AtomicUsize::new(0);

struct Sha;
impl Hash for Sha {
    fn sha256(input: &[u8]) -> [u8; 32] {
        HASHES.fetch_add(1, Ordering::Relaxed);
        INPUT_BYTES.fetch_add(input.len(), Ordering::Relaxed);
        let mut child = Command::new("openssl").args(["dgst","-sha256","-binary"])
            .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        child.stdin.take().unwrap().write_all(input).unwrap();
        let result=child.wait_with_output().unwrap();
        assert!(result.status.success());
        result.stdout.try_into().unwrap()
    }
}
struct Line { key: Address, action: String, data: Vec<u8>, attempted: bool, target: usize }

fn parse(line:String) -> Line {
    let mut words=line.split_whitespace();
    let mut item=Line {action: words.next().unwrap().to_owned(), data:Vec::new(),
        key:Address{lifetime:words.next().unwrap().parse().unwrap(),attempt:words.next().unwrap().parse().unwrap()},
        attempted:false,target:0};
    match item.action.as_str() {
        "register" | "stop" => {},
        "header" | "body" => {
            let hex=words.next().unwrap_or("");
            assert!(hex.is_ascii() && hex.len()%2==0);
            item.data=(0..hex.len()).step_by(2).map(|i|u8::from_str_radix(&hex[i..i+2],16).unwrap()).collect();
        },
        "fill" => {let n:usize=words.next().unwrap().parse().unwrap();let seed:u8=words.next().unwrap().parse().unwrap();
            item.data=(0..n).map(|i| seed.wrapping_add(i as u8)).collect();},
        "publish" => {item.attempted=words.next().unwrap().parse::<u8>().unwrap()!=0;item.target=words.next().unwrap().parse().unwrap();},
        _ => panic!("reached invalid command"),
    }
    assert!(words.next().is_none());item
}
fn main() {
    let n=std::env::args().nth(1).unwrap().parse::<usize>().unwrap();
    let lines:Vec<Line>=io::stdin().lock().lines().take(n).map(|line|parse(line.unwrap())).collect();
    let script:Vec<Request>=lines.iter().map(|r|match r.action.as_str() {
        "register"=>Request::Register(r.key),"header"=>Request::Call(r.key,Input::Header(&r.data)),
        "body"|"fill"=>Request::Call(r.key,Input::Body(&r.data)),"stop"=>Request::Call(r.key,Input::Stop),
        "publish"=>Request::Call(r.key,Input::Publish(r.attempted,r.target)),_=>unreachable!()
    }).collect();
    let mut bank=Bank::<Sha>::empty();let (out,_)=batch(&mut bank,&script);
    for r in out {
        match r {
            Outcome::Registration(b)=>println!("register {}",b as u8),
            Outcome::Call(Reply::Ignored)=>println!("ignored"),
            Outcome::Call(Reply::Consumed(k))=>println!("used {k}"),
            Outcome::Call(Reply::Sent(s))=>println!("sent {}",s.iter().map(|b|format!("{b:02x}")).collect::<String>()),
            Outcome::Call(Reply::Stopped)=>println!("stopped"),
        }
    }
    println!("hash {} {}",HASHES.load(Ordering::Relaxed),INPUT_BYTES.load(Ordering::Relaxed));
}
