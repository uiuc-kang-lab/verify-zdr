use application_scheduler::{ProtectedConversation,WireController};
type Control<'a> = WireController<'a,Recorder,Identity,TestDigest,PrivateTransport,PrivateTransport,PrivateHandler>;
type Protected = ProtectedConversation<Recorder,Identity,TestDigest,PrivateTransport,PrivateTransport,PrivateHandler>;

fn transfer(p:&mut Control<'_>,side:Side,wire:&[u8]) {
    let mut offset=0;
    while let Some(need)=p.next_read(side) {
        let n=need.min(5);
        assert!(matches!(p.wire(side,Event::Read(Transfer::Progress(&wire[offset..offset+n]))),Outcome::Applied(true)));
        offset+=n;
    }
    assert_eq!(offset,wire.len());
}
fn flush_wire(p:&mut Control<'_>,side:Side)->Vec<u8> {
    let mut out=Vec::new();
    while let Some(need)=p.next_write(side) {
        let n=need.min(7);
        let Outcome::Bytes(part)=p.wire(side,Event::Write(Transfer::Progress(n))) else {panic!()};
        assert_eq!(n,part.len());
        out.extend(part);
    }
    assert!(matches!(p.wire(side,Event::Flush(true)),Outcome::Applied(true)));
    out
}

fn conversation(case:&str) {
    let (mut m,seen)=configured(&[1]);
    let first=first_wire(&mut m,0,true);
    first_read(&mut m,1,&first,true);
    let second=drain(&mut m,Server,1,true);
    body(&mut m,Client,0,&second);
    let private_calls=Rc::new(RefCell::new(Vec::new()));
    let handler=PrivateHandler{calls:private_calls.clone(),completion:if case=="rejected" {Completion::Rejected} else {Completion::Complete(6)}};
    let mut ticket=Protected::protect(m,0,1,PrivateTransport,PrivateTransport,handler,*b"client-A",64,32).unwrap();
    let mut p=ticket.controller();
    for side in [Client,Server] {
        for ev in [Event::ReceiptDecision(true),Event::SendLength(20),Event::SendRecord(vec![9;20],true),Event::Dispatch] {
            assert!(matches!(p.wire(side,ev),Outcome::Unavailable));
        }
    }
    assert!(matches!(ticket.request(b"hello"),Outcome::Applied(true)));
    let mut p=ticket.controller();
    let mut request=flush_wire(&mut p,Client);
    if case=="request-tag" { *request.last_mut().unwrap() ^= 1; }
    transfer(&mut p,Server,&request);
    assert!(matches!(p.wire(Server,Event::Dispatch),Outcome::Unavailable));
    ticket.serve(ReleaseMode::Record);
    ticket.serve(ReleaseMode::Record);
    let mut p=ticket.controller();
    if case=="request-tag" {
        assert!(private_calls.borrow().is_empty() && p.next_write(Server).is_none());
        assert!(matches!(p.wire(Server,Event::SendRecord(vec![0;20],false)),Outcome::Unavailable));
        assert!(ticket.deliver().is_none());
        return;
    }
    assert_eq!(&*private_calls.borrow(),&[b"hello".to_vec()]);
    let mut response=flush_wire(&mut p,Server);
    match case {
        "response-tag" => *response.last_mut().unwrap() ^= 1,
        "wrong-id" => response[5] ^= 1,
        _ => {}
    }
    transfer(&mut p,Client,&response);
    assert!(matches!(p.wire(Client,Event::Dispatch),Outcome::Unavailable));
    assert!(matches!(p.wire(Client,Event::ReceiptDecision(true)),Outcome::Unavailable));
    p.finish();
    p.finish();
    let log=seen.borrow();
    let received=log.last().unwrap();
    assert_eq!(received.bytes,response[4..]);
    assert_eq!(received.call,Call{channel:Input::InitiatorReceive,session:0,context:1});
    assert!(matches!(p.wire(Client,Event::ReceiptDecision(true)),Outcome::Unavailable));
    if matches!(case,"wrong-id"|"response-tag") {
        assert_eq!(p.status(Client),Position::Application(Stage::Closed));
        assert!(p.next_write(Client).is_none());
        assert!(ticket.deliver().is_none());
        return;
    }
    if matches!(case,"before-flush"|"failed-flush") {
        let mut bytes=Vec::new();
        while let Some(n)=p.next_write(Client) {
            let Outcome::Bytes(b)=p.wire(Client,Event::Write(Transfer::Progress(n))) else {panic!()};
            bytes.extend(b);
        }
        assert_eq!(bytes.len(),36);
        assert_eq!(bytes,framed(&TestDigest::digest(&response[4..])));
        if case=="failed-flush" {
            assert!(matches!(p.wire(Client,Event::Flush(false)),Outcome::Applied(true)));
            assert_eq!(p.status(Client),Position::Application(Stage::Closed));
            assert!(matches!(p.wire(Client,Event::Flush(true)),Outcome::Applied(false)));
        }
        assert!(ticket.deliver().is_none());
        return;
    }
    let receipt=flush_wire(&mut p,Client);
    assert_eq!(receipt,framed(&TestDigest::digest(&response[4..])));
    transfer(&mut p,Server,&receipt);
    assert!(matches!(p.wire(Server,Event::Dispatch),Outcome::Applied(true)));
    assert_eq!(p.status(Client),Position::Application(Stage::Done));
    assert_eq!(p.status(Server),Position::Application(Stage::Done));
    let result=ticket.deliver().unwrap();
    let (status,payload)=if case=="rejected" {(1,&b""[..])} else {(0,&b"secret"[..])};
    assert_eq!(result.status,status);
    assert_eq!(result.record,[&[2u8][..],b"client-A",&[status],payload].concat());
}
fn foreign_context() {
    let (mut m,_)=configured(&[1,0]);
    for (i,c) in [(0,1),(1,0)] {
        let wire=first_wire(&mut m,i,true);
        first_read(&mut m,c,&wire,true);
        let reply=drain(&mut m,Server,c,true);
        body(&mut m,Client,i,&reply);
    }
    let h=PrivateHandler{calls:Rc::new(RefCell::new(Vec::new())),completion:Completion::Failed};
    assert!(Protected::protect(m,0,0,PrivateTransport,PrivateTransport,h,*b"client-A",64,32).is_none());
}
fn main() {
    foreign_context();
    for c in ["success","rejected","request-tag","response-tag","wrong-id","before-flush","failed-flush"] {conversation(c);}
    println!("seven joint conversations, validated private delivery, protected sends and receives, final receipt flush and nonzero status");
}
