// An in-memory, preconfigured public route. All coins, requests and responses
// are the inherited fixture's public data; the evidence marker is invalid.
use b::{fixed_route::{self,Route,Action,Outcome},fixed_round,responder_book::Cap};
type Mounted=Cap<noise::Primitives,Restricted,Audit,HashChoiceOnly,Peer,ExampleHandler>;
fn wired(mode:Mode,owner:usize,credit:usize)->(Route<Mounted>,Rc<RefCell<Trace>>,Rc<RefCell<usize>>){
    let log=Rc::new(RefCell::new(vec![]));let calls=Rc::new(RefCell::new(0usize));
    let trace=Rc::new(RefCell::new(Trace::default()));let mut fields=[[0;32];4];
    fields[3]=digest(&preimage::configuration(64,64));
    let issuer=Restricted{mode:if matches!(mode,Mode::NoAuthority){3}else{0},log};
    let provider=Provider::<_,_,_,HashChoiceOnly>::new(
        b::noise::Noise::<_,SharedHash<HashChoiceOnly>>::new(engine(41)),issuer,Audit,
        Request{context:owner,nonce:[0;32],fields,req:64,rsp:64},Ghost::assume_new());
    let peer=Peer{queued:frame(&NONCE).into(),current:vec![],trace:trace.clone(),mode,pending:None,client:None};
    let r=fixed_route::provision(provider,peer,ExampleHandler(calls.clone()),credit);
    (r,trace,calls)
}
fn route_cases(){
    let mut forward=Forward::new(None);
    let mut absent=Route::<Mounted>::unavailable(1);
    assert!(matches!(fixed_round::dispatch(&mut absent,Action::Forward(3),&mut forward),Outcome::Unavailable));
    assert!(matches!(fixed_round::dispatch(&mut absent,Action::Forward(3),&mut forward),Outcome::NoCredit));
    let (mut wrong,t,c)=wired(Mode::Ordinary,3,1);
    assert!(matches!(fixed_round::dispatch(&mut wrong,Action::Forward(42),&mut forward),Outcome::Unavailable));
    assert!(matches!(fixed_round::dispatch(&mut wrong,Action::Forward(3),&mut forward),Outcome::NoCredit));
    assert_eq!((t.borrow().frames,t.borrow().read,*c.borrow()),(0,0,0));
    let (mut stop,t,c)=wired(Mode::Ordinary,3,2);
    assert!(matches!(fixed_round::dispatch(&mut stop,Action::Wait,&mut forward),Outcome::Waiting));
    assert!(matches!(fixed_round::dispatch(&mut stop,Action::Stop,&mut forward),Outcome::Halted));
    assert!(matches!(fixed_round::dispatch(&mut stop,Action::Forward(3),&mut forward),Outcome::Halted));
    assert_eq!((t.borrow().frames,t.borrow().read,*c.borrow()),(0,0,0));
    let cases=[
        (Mode::NoAuthority,None,End::Refused(Stage::Challenge),(0,36,0,false)),
        (Mode::ShortFirst,None,End::Refused(Stage::First),(1,87,0,false)),
        (Mode::ShortReceipt,None,End::Refused(Stage::Receipt),(3,152+ASK.len(),1,true)),
        (Mode::Ordinary,Some(Stage::Challenge),End::Stopped(Stage::Challenge),(0,0,0,false)),
        (Mode::Ordinary,Some(Stage::First),End::Stopped(Stage::First),(1,36,0,false)),
        (Mode::Ordinary,Some(Stage::Receipt),End::Stopped(Stage::Receipt),(3,117+ASK.len(),1,true)),
        (Mode::Ordinary,None,End::Matched,(3,153+ASK.len(),1,true)),
    ];
    for &(mode,cut,end,want) in &cases {
        let (mut route,trace,calls)=wired(mode,3,3);
        let mut schedule=Forward::new(cut);
        assert!(matches!(fixed_round::dispatch(&mut route,Action::Forward(3),&mut schedule),Outcome::Service(e) if e==end));
        assert!(matches!(fixed_round::dispatch(&mut route,Action::Forward(3),&mut schedule),Outcome::Unavailable));
        let t=trace.borrow();
        assert_eq!((t.frames,t.read,*calls.borrow(),t.verified_answer),want);
        if t.frames>0 {assert!(t.marker_rejected);}
    }
}
