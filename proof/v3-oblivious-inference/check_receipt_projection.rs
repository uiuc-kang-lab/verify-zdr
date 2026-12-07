// Runtime control for the verified renderer, using an independent SHA-256 provider.
#[path="receipt_projection.rs"]
mod receipt_projection;

static HASH_CALLS: std::sync::atomic::AtomicUsize=std::sync::atomic::AtomicUsize::new(0);
struct Sha;
impl confined_boundary::effects::Hash for Sha {
    fn sha256(input:&[u8])->[u8;32] {
        use std::io::Write;
        use std::process::{Command,Stdio};
        HASH_CALLS.fetch_add(1,std::sync::atomic::Ordering::Relaxed);
        assert_eq!(input.len(),46);
        let mut child=Command::new("openssl").args(["dgst","-sha256","-binary"])
            .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        child.stdin.take().unwrap().write_all(input).unwrap();
        let out=child.wait_with_output().unwrap();
        assert!(out.status.success());
        out.stdout.try_into().unwrap()
    }
}

fn check_receipt(response:&[u8],expected:&[u8]) {
    use receipt_projection::render;
    use std::sync::atomic::Ordering::Relaxed;
    assert_eq!((response.len(),expected.len()),(50,36));
    for cut in 0..=36 {
        let mut cache=None;
        let mut got=[0u8;36];
        HASH_CALLS.store(0,Relaxed);
        let known=if cut<=4 {&response[..0]} else {response};
        assert!(render::<Sha>(known,0,&mut got[..cut],&mut cache));
        assert_eq!(&got[..cut],&expected[..cut]);
        assert_eq!(HASH_CALLS.load(Relaxed),usize::from(cut>4));
        assert!(render::<Sha>(response,cut,&mut got[cut..],&mut cache));
        assert_eq!(&got,expected);
        assert_eq!(HASH_CALLS.load(Relaxed),1);
    }
    for end in 0..50 {
        let mut cache=None;
        let mut out=[0xa5;1];
        assert!(!render::<Sha>(&response[..end],4,&mut out,&mut cache));
        assert_eq!(out,[0xa5]);
        assert!(cache.is_none());
    }
    let mut malformed=response.to_vec();
    malformed[3]=45;
    for (wire,from) in [(&malformed[..],4),(response,36),(response,usize::MAX)] {
        assert!(!render::<Sha>(wire,from,&mut [0u8;1],&mut None));
    }
}

// Feed the production server reader through its normal checked-stream adapter.
struct ReceiptInput<'a> {
    bytes: &'a [u8],
    consumed: &'a std::cell::Cell<usize>,
}
impl confined_boundary::stream::Raw for ReceiptInput<'_> {
    fn read_once(&mut self, dest:&mut[u8])->confined_boundary::stream::Step {
        let offset = self.consumed.get();
        let count = dest.len().min(3).min(self.bytes.len()-offset);
        dest[..count].copy_from_slice(&self.bytes[offset..offset+count]);
        self.consumed.set(offset+count);
        confined_boundary::stream::Step::Progress(count)
    }
    fn write_once(&mut self,_:&[u8])->confined_boundary::stream::Step {
        panic!("server receipt check attempted to write")
    }
    fn flush_once(&mut self)->bool {panic!("server receipt check attempted to flush")}
}

fn check_server(response:&[u8],receipt:&[u8]) {
    let check = |bytes:&[u8],expected:bool,used:usize| {
        let consumed = std::cell::Cell::new(0);
        let mut io = confined_boundary::stream::Checked::new(ReceiptInput{bytes,consumed:&consumed});
        assert_eq!(confined_boundary::receipt::confirm::<_,Sha>(&mut io,response),expected);
        assert_eq!(consumed.get(),used);
    };
    for end in 0..=receipt.len() {
        check(&receipt[..end],end==36,end);
    }
    let mut wrong = receipt.to_vec();
    wrong[35] ^= 1;
    check(&wrong,false,36);
    for length in [0,1,31,33] {
        let mut framed = receipt.to_vec();
        framed[3] = length;
        check(&framed,false,if (1..=32).contains(&length) {4+usize::from(length)} else {4});
    }
    let stream = [receipt,receipt].concat();
    check(&stream,true,36);
}

fn main() {
    let mut paths=std::env::args_os().skip(1).peekable();
    assert!(paths.peek().is_some());
    while let Some(path)=paths.next() {
        let response=std::fs::read(path).unwrap();
        let receipt=std::fs::read(paths.next().unwrap()).unwrap();
        check_receipt(&response,&receipt);
        check_server(&response,&receipt);
    }
    println!("verified receipt rendering, server confirmation, and exact consumption at every cut");
}
