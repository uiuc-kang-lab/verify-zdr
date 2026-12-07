use confined_boundary::effects::Hash;
use confined_boundary::online_receipt::{Capture, Header};
use std::io::{self, BufRead, Write};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

static HASHES: AtomicUsize = AtomicUsize::new(0);
struct Sha;
impl Hash for Sha {
    fn sha256(input: &[u8]) -> [u8; 32] {
        HASHES.fetch_add(1, Ordering::Relaxed);
        let mut child = Command::new("openssl")
            .args(["dgst", "-sha256", "-binary"])
            .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        child.stdin.take().unwrap().write_all(input).unwrap();
        let result = child.wait_with_output().unwrap();
        assert!(result.status.success());
        result.stdout.try_into().unwrap()
    }
}
fn unhex(s: &str) -> Vec<u8> {
    assert!(s.is_ascii() && s.len() % 2 == 0);
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i+2], 16).unwrap()).collect()
}
struct Lane {
    header: Header,
    capture: Option<Capture>,
    published: usize,
}
impl Lane {
    fn empty() -> Self { Self { header: Header::empty(), capture: None, published: 0 } }
    fn response(&mut self, bytes: &[u8]) {
        let used = if self.capture.is_some() { 0 } else {
            let n = self.header.push(bytes);
            self.capture = self.header.open::<Sha>();
            n
        };
        if let Some(frame) = self.capture.as_mut() {
            assert_eq!(frame.fragment::<Sha>(&bytes[used..]), bytes.len() - used);
        } else { assert_eq!(used, bytes.len()); }
    }
}
fn edges() {
    for n in [0u32, 25, 61467, u32::MAX] {
        assert!(Capture::start::<Sha>(&n.to_be_bytes()).is_none());
    }
    for n in [26u32, 27, 256, 61466] {
        let bytes = (0..n).map(|i| (i % 251) as u8).collect::<Vec<_>>();
        let mut header=Header::empty();
        for &b in n.to_be_bytes().iter().take(3) {
            assert_eq!(header.push(&[b]), 1);
            assert!(header.open::<Sha>().is_none());
        }
        assert_eq!(header.push(&[n.to_be_bytes()[3], 77]), 1);
        let mut frame=header.open::<Sha>().unwrap();
        assert_eq!(frame.fragment::<Sha>(&bytes[..bytes.len()-1]), bytes.len()-1);
        assert!(frame.extend::<Sha>(true, 1).is_none());
        assert_eq!(frame.fragment::<Sha>(&[bytes[bytes.len()-1],88]),1);
        assert_eq!(frame.fragment::<Sha>(&[99]),0);
        assert!(frame.extend::<Sha>(false,36).is_none());
        let baseline=HASHES.load(Ordering::Relaxed);
        assert_eq!(frame.extend::<Sha>(true,0).unwrap(),vec![]);
        assert_eq!(frame.extend::<Sha>(true,4).unwrap(),vec![0,0,0,32]);
        assert!(frame.extend::<Sha>(true,3).is_none());
        assert!(frame.extend::<Sha>(true,37).is_none());
        assert_eq!(HASHES.load(Ordering::Relaxed),baseline);
        let mut body=frame.extend::<Sha>(true,5).unwrap();
        assert!(frame.extend::<Sha>(true,5).unwrap().is_empty());
        body.extend(frame.extend::<Sha>(true,36).unwrap());
        assert_eq!(HASHES.load(Ordering::Relaxed),baseline+1);
        println!("{} {}",n,body.iter().map(|b|format!("{b:02x}")).collect::<String>());
    }
}
fn main() {
    let arg = std::env::args().nth(1).unwrap();
    if arg=="edges" { edges(); return; }
    let limit=arg.parse::<usize>().unwrap();
    let mut lanes=[Lane::empty(),Lane::empty()];
    for line in io::stdin().lock().lines().take(limit) {
        let line=line.unwrap();
        let fields:Vec<_>=line.split_whitespace().collect();
        let mut out=Vec::new();
        match fields.as_slice() {
            ["wait"] => {}
            ["response",lane,data] => lanes[lane.parse::<usize>().unwrap()].response(&unhex(data)),
            ["publish",lane,count] => {
                let item=&mut lanes[lane.parse::<usize>().unwrap()];
                item.published+=count.parse::<usize>().unwrap();
                out=item.capture.as_mut().unwrap().extend::<Sha>(true,item.published).unwrap();
            }
            _ => panic!("invalid command"),
        }
        let data:String=out.iter().map(|b|format!("{b:02x}")).collect();
        println!("{} {}",HASHES.load(Ordering::Relaxed),data);
    }
}
