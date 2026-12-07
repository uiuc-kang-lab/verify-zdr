// stream_adapter.rs is extracted byte for byte from tee/nitro/src/protocol.rs.
use confined_boundary::effects::Hash;
use confined_boundary::metered_receipt_bank::{Address,Reply};
use confined_boundary::receiver::{Action,Notice,Receiver};
use confined_boundary::stream::{Raw,Step};
use std::io::{self,Read,Write};
use std::os::unix::net::UnixStream;
use std::process::{Command,Stdio};
use std::sync::atomic::{AtomicUsize,Ordering};
include!("stream_adapter.rs");

static HASHES: AtomicUsize=AtomicUsize::new(0);
static BYTES: AtomicUsize=AtomicUsize::new(0);
struct Sha;
impl Hash for Sha {
    fn sha256(bytes:&[u8])->[u8;32] {
        HASHES.fetch_add(1,Ordering::Relaxed);BYTES.fetch_add(bytes.len(),Ordering::Relaxed);
        let mut p=Command::new("openssl").args(["dgst","-sha256","-binary"])
            .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        p.stdin.take().unwrap().write_all(bytes).unwrap();
        let result=p.wait_with_output().unwrap();
        assert!(result.status.success());result.stdout.try_into().unwrap()
    }
}
fn unhex(text:&str)->Vec<u8>{
    assert!(text.is_ascii() && text.len()%2==0);
    (0..text.len()).step_by(2).map(|i|u8::from_str_radix(&text[i..i+2],16).unwrap()).collect()
}
fn hex(bytes:&[u8])->String{bytes.iter().map(|b|format!("{b:02x}")).collect()}
fn key(i:u64)->Address{Address{lifetime:i,attempt:19}}
fn pair_run(args:&[String]){
    let frames=[unhex(&args[0]),unhex(&args[1])];
    let mut peers=Vec::new();let mut ports=Vec::new();
    let tail=[0x71,0x72,0x73,0x74,0x75];
    for (i,frame) in frames.iter().enumerate(){
        let (client,mut peer)=UnixStream::pair().unwrap();
        // Read this pre-enrollment prefix from the very same handle.
        peer.write_all(&[0x52;52]).unwrap();
        peer.write_all(frame).unwrap();
        let expected=u32::from_be_bytes(frame[..4].try_into().unwrap()) as usize;
        if frame.len()==4+expected{peer.write_all(&tail).unwrap();}
        peer.shutdown(std::net::Shutdown::Write).unwrap();
        peers.push(peer);ports.push(client);
        assert!(i<=1);
    }
    let mut rx=Receiver::<_,Sha>::new();
    for (i,port) in ports.iter_mut().enumerate(){
        let mut raw=StreamIo(port);let mut previous=[0;52];
        assert_eq!(raw.read_once(&mut previous),Step::Progress(52));
        assert_eq!(previous,[0x52;52]);assert_eq!(rx.register(key(i as u64),raw),Some(i));
    }
    let mut foreign=io::Cursor::new(Vec::new());
    assert_eq!(io_step(foreign.read(&mut [0u8;3])),Step::Progress(0));
    assert!(matches!(rx.pump(20,&mut[0;1]),Notice::Idle));
    let mut reads=[Vec::new(),Vec::new()];let mut ended=[false;2];
    let mut received=[Vec::new(),Vec::new()];let mut outputs=[Vec::new(),Vec::new()];
    for turn in 0..200 {
        let i=turn%2;if ended[i]{continue;}
        let mut scratch=[0xab;97];
        let cap=[0,2,1,11,97][(turn/2+i)%5];
        let out=rx.pump(i,&mut scratch[..cap]);
        match out {
            Notice::Idle if cap==0=>{},
            Notice::Idle=>ended[i]=true,
            Notice::Read(Step::Progress(n))=>{
                reads[i].push(n);received[i].extend_from_slice(&scratch[..n]);
                if n==0{ended[i]=true;}
            }
            _=>panic!("unexpected I/O"),
        }
        if ended.iter().all(|&x|x){break;}
    }
    assert_eq!(ended,[true;2]);assert_eq!(received,frames);
    for i in [1,0] {
        for target in [4,4,5,36,36] {
            match rx.act(i,Action::Publish(true,target)){
                Reply::Sent(x)=>outputs[i].extend(x),Reply::Ignored=>{},_=>unreachable!(),
            }
        }
        assert!(matches!(rx.pump(i,&mut [0;11]),Notice::Idle));
    }
    drop(rx);
    for i in 0..2{
        let mut queued=Vec::new();ports[i].read_to_end(&mut queued).unwrap();
        assert_eq!(queued,if outputs[i].is_empty(){&[][..]}else{&tail[..]});
        println!("{} {} {} {} {}",i,received[i].len(),hex(&outputs[i]),hex(&queued),
                 reads[i].iter().map(usize::to_string).collect::<Vec<_>>().join(","));
    }
    println!("hash {} {}",HASHES.load(Ordering::Relaxed),BYTES.load(Ordering::Relaxed));
}
#[derive(Default)]
struct Fault {calls:usize, data:io::Cursor<Vec<u8>>}
impl Read for Fault {
    fn read(&mut self,dst:&mut[u8])->io::Result<usize>{
        self.calls+=1;
        match self.calls{1=>Err(io::ErrorKind::Interrupted.into()),3=>Err(io::ErrorKind::ConnectionReset.into()),_=>self.data.read(dst)}
    }
}
impl Write for Fault{
    fn write(&mut self,_:&[u8])->io::Result<usize>{unreachable!()} fn flush(&mut self)->io::Result<()>{Ok(())}
}
fn errors(){
    let mut source=Fault{calls:0,data:io::Cursor::new(vec![0,0,0,26,7])};
    let mut second=Fault::default();let mut rx=Receiver::<_,Sha>::new();
    assert_eq!(rx.register(key(0),StreamIo(&mut source)),Some(0));
    assert_eq!(rx.register(key(0),StreamIo(&mut second)),None);
    let mut buf=[9u8;11];
    assert!(matches!(rx.pump(0,&mut buf),Notice::Read(Step::Interrupted)));
    assert!(matches!(rx.pump(0,&mut buf[..2]),Notice::Read(Step::Progress(2))));
    assert!(matches!(rx.pump(0,&mut buf),Notice::Read(Step::Failed)));
    assert!(matches!(rx.pump(0,&mut buf),Notice::Idle));
    assert!(matches!(rx.act(0,Action::Publish(true,36)),Reply::Ignored));
    drop(rx);assert_eq!((source.calls,second.calls,source.data.position()),(3,0,2));
    let (mut a,mut b)=UnixStream::pair().unwrap();b.write_all(&[0,0,0,25,77,88]).unwrap();
    b.shutdown(std::net::Shutdown::Write).unwrap();
    let mut rx=Receiver::<_,Sha>::new();rx.register(key(8),StreamIo(&mut a));
    assert!(matches!(rx.pump(0,&mut buf),Notice::Read(Step::Progress(4))));
    assert!(matches!(rx.pump(0,&mut buf),Notice::Idle));drop(rx);
    let mut left=Vec::new();a.read_to_end(&mut left).unwrap();assert_eq!(left,[77,88]);
    let (mut a,mut b)=UnixStream::pair().unwrap();b.write_all(&[0,0,0,26,8]).unwrap();
    b.shutdown(std::net::Shutdown::Write).unwrap();let mut rx=Receiver::<_,Sha>::new();
    rx.register(key(9),StreamIo(&mut a));assert!(matches!(rx.act(0,Action::Stop),Reply::Stopped));
    assert!(matches!(rx.pump(0,&mut buf),Notice::Idle));drop(rx);
    let mut left=Vec::new();a.read_to_end(&mut left).unwrap();assert_eq!(left,[0,0,0,26,8]);
    println!("ok");
}
fn main(){let args:Vec<_>=std::env::args().skip(1).collect();if args==["errors"]{errors()}else{pair_run(&args);}}
