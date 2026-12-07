// The checker prepends the frozen recording game and both protected transports.
thread_local! {static HASH_INPUTS:RefCell<Vec<Vec<u8>>>=const {RefCell::new(Vec::new())};}
use application_scheduler::application_lane::ReceiptWork;

fn joint_case(n:usize, flush:Option<bool>, correct:bool) {
    let (mut m,seen)=configured(&[1]);
    let first=first_wire(&mut m,0,true);
    first_read(&mut m,1,&first,true);
    let second=drain(&mut m,Server,1,true);
    body(&mut m,Client,0,&second);
    let calls=Rc::new(RefCell::new(Vec::new()));
    let handler=PrivateHandler{calls:calls.clone(),completion:Completion::Complete(6)};
    let mut ticket=Protected::protect(m,0,1,PrivateTransport,PrivateTransport,handler,*b"client-A",64,32).unwrap();
    assert!(matches!(ticket.request(b"hello"),Outcome::Applied(true)));
    let mut p=ticket.controller();
    let request=flush_wire(&mut p,Client);
    transfer(&mut p,Server,&request);
    ticket.serve(ReleaseMode::Record);
    let mut p=ticket.controller();
    let response=flush_wire(&mut p,Server);
    transfer(&mut p,Client,&response);
    p.finish();
    assert_eq!(&*calls.borrow(),&[b"hello".to_vec()]);
    let mut receipt=Vec::new();
    while let Some(need)=p.next_write(Client) {
        let Outcome::Bytes(b)=p.wire(Client,Event::Write(Transfer::Progress(need))) else {panic!()};
        receipt.extend(b);
    }
    assert_eq!(receipt,framed(&TestDigest::digest(&response[4..])));
    if let Some(ok)=flush {
        let mut report=Some(ReceiptWork{hashed_bytes:usize::MAX,compared:true});
        assert!(matches!(p.observed_wire(Client,Event::Flush(ok),&mut report),Outcome::Applied(true)));
        assert!(report.is_none());
    }
    let mut observed_body=receipt[4..4+n].to_vec();
    if !correct {observed_body[n-1]^=1;}
    let wire=framed(&observed_body);
    HASH_INPUTS.with(|h|h.borrow_mut().clear());
    let before=seen.borrow().len();
    let mut work=Some(ReceiptWork{hashed_bytes:usize::MAX,compared:true});
    for chunk in [&wire[..2],&wire[2..4],&wire[4..]] {
        assert!(matches!(p.observed_wire(Server,Event::Dispatch,&mut work),Outcome::Applied(false)));
        assert!(work.is_none());
        assert!(matches!(p.observed_wire(Server,Event::Read(Transfer::Progress(chunk)),&mut work),Outcome::Applied(true)));
        assert!(work.is_none());
    }
    assert!(matches!(p.observed_wire(Client,Event::Dispatch,&mut work),Outcome::Unavailable));
    assert!(work.is_none());
    assert!(matches!(p.observed_wire(Server,Event::Dispatch,&mut work),Outcome::Applied(true)));
    assert_eq!(work,Some(ReceiptWork{hashed_bytes:response.len()-4,compared:n==32}));
    assert_eq!(p.status(Server),Position::Application(if n==32 && correct {Stage::Done} else {Stage::Closed}));
    assert!(matches!(p.observed_wire(Server,Event::Dispatch,&mut work),Outcome::Unavailable));
    assert!(work.is_none());
    assert_eq!(seen.borrow().len(),before);
    HASH_INPUTS.with(|h|assert_eq!(h.take(),vec![response[4..].to_vec()]));
    let private=ticket.deliver();
    if flush==Some(true) {
        let r=private.unwrap();
        assert_eq!(r.status,0);
        assert_eq!(r.record,[&[2u8][..],b"client-A",&[0u8],b"secret"].concat());
    } else {assert!(private.is_none());}
}

fn main(){
    for n in [1,7,31] { joint_case(n,None,true); }
    joint_case(31,Some(true),true);
    joint_case(32,Some(true),true);
    joint_case(32,Some(true),false);
    joint_case(32,Some(false),true);
    println!("seven protected schedules, exact service hash inputs, terminal retries and private result gated by client flush");
}
