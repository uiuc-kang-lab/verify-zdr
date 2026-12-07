// The checker prepends the pinned recorder and scheduling helpers to this independent binary.
use application_scheduler::{ReleaseMode, ServiceEndpoint, ServiceOwner};
use confined_boundary::composition::{Failure, Handler, Transport};
use confined_boundary::Completion;

struct PrivateTransport;
impl Transport for PrivateTransport {
    fn open(&mut self, cipher:&[u8], plain:&mut[u8])->Result<usize,Failure> {
        let n=cipher.len()-16;
        if cipher[n..] != [0xd3;16] { return Err(Failure::Crypto); }
        plain.copy_from_slice(&cipher[..n]);
        Ok(n)
    }
    fn seal(&mut self, _record:&[u8], _cipher:&mut[u8])->Result<usize,Failure> {
        panic!("the addressed game must perform the only response seal")
    }
}
struct PrivateHandler { calls:Rc<RefCell<Vec<Vec<u8>>>>, completion: Completion }
impl Handler for PrivateHandler {
    fn invoke(&mut self, request:&[u8], out:&mut[u8])->Completion {
        self.calls.borrow_mut().push(request.to_vec());
        out[..6].copy_from_slice(b"secret");
        match self.completion { Completion::Complete(n)=>Completion::Complete(n), Completion::Rejected=>Completion::Rejected,
            Completion::Cancelled=>Completion::Cancelled, Completion::Failed=>Completion::Failed }
    }
}

fn trial(mode:ReleaseMode, completion:Completion, status:u8, valid_tag:bool, valid_envelope:bool) {
    let (mut s,seen)=configured(&[1,0]);
    let wire=first_wire(&mut s,0,true);
    first_read(&mut s,1,&wire,true);
    drain(&mut s,Server,1,true);
    let mut s=ServiceOwner::own(s);
    let calls=Rc::new(RefCell::new(Vec::new()));
    let h=PrivateHandler{calls:calls.clone(),completion};
    let mut ep=ServiceEndpoint::new(1,PrivateTransport,h);
    let mut foreign=ServiceEndpoint::new(0,PrivateTransport,PrivateHandler{calls:calls.clone(),completion:Completion::Failed});
    let request=[&[if valid_envelope {1u8} else {0xff}][..], b"client-B", b"hello, handler!"].concat();
    let cipher=[request.as_slice(),&[if valid_tag {0xd3} else {0x90};16]].concat();
    let wire=framed(&cipher);
    let mut off=0;
    while let Some(need)=s.next_read(Server,1) {
        let n=need.min(9);
        assert!(matches!(s.step(Server,1,Event::Read(Transfer::Progress(&wire[off..off+n]))),Outcome::Applied(true)));
        s.serve(&mut foreign,mode,100,19);
        assert!(calls.borrow().is_empty());
        off+=n;
    }
    assert_eq!(off,wire.len());
    assert!(matches!(s.step(Server,1,Event::Dispatch),Outcome::Unavailable));
    assert!(matches!(s.step(Server,1,Event::SendLength(16)),Outcome::Unavailable));
    assert!(matches!(s.step(Server,1,Event::SendRecord(vec![0;16],true)),Outcome::Unavailable));
    s.serve(&mut ep,mode,100,19);
    s.serve(&mut ep,mode,100,19);
    assert_eq!(seen.borrow()[0],Submitted { call:Call{channel:Input::ResponderReceive,context:1,session:0},
        bytes:cipher,use_original:None });
    if !valid_tag || !valid_envelope {
        assert_eq!(seen.borrow().len(),1);
        assert!(calls.borrow().is_empty());
        return;
    }
    assert_eq!(&*calls.borrow(),&[b"hello, handler!".to_vec()]);
    assert_eq!(seen.borrow().len(),2);
    let record = [&[2u8][..], b"client-B", &[status], if status==0 {&b"secret"[..]} else {&[][..]}].concat();
    let expected = if mode==ReleaseMode::Record {record} else {expected_plain(Server,record.len())};
    assert_eq!(seen.borrow()[1],Submitted { call:Call {channel:Input::ResponderSend,context:1,session:0},
        bytes:expected,use_original:Some(false) });
}

fn main() {
    for mode in [ReleaseMode::Record,ReleaseMode::Length] {
        for (c,code) in [(Completion::Complete(6),0),(Completion::Complete(20),3),(Completion::Rejected,1),
                           (Completion::Cancelled,2),(Completion::Failed,3)] {
            trial(mode,c,code,true,true);
        }
        trial(mode,Completion::Complete(6),0,false,true);
        trial(mode,Completion::Complete(6),0,true,false);
    }
    println!("14 addressed service runs, both releases, five completion paths, authentication and envelope rejection");
}
