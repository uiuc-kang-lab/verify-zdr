// Compiled with the parent's ordinary public test fixture. Every new activation
// stops before the challenge read. There is no approval assumption in these tests.
use b::responder_book::{Cap,Factory,Setup};
use b::responder_public::{act,public_batch,Command,Effect,Operation};

type ExampleCap=Cap<noise::Primitives,Restricted,Audit,HashChoiceOnly,Peer,ExampleHandler>;

fn fresh(owner:usize) -> ExampleCap {
    let issuer=Restricted{mode:3,log:Rc::new(RefCell::new(Vec::new()))};
    let mut fields=[[0;32];4];
    fields[3]=digest(&preimage::configuration(64,64));
    let provider=Provider::<_,_,_,HashChoiceOnly>::new(
        b::noise::Noise::<_,SharedHash<HashChoiceOnly>>::new(engine(41)),issuer,Audit,
        Request{context:owner,nonce:[0;32],fields,req:64,rsp:64},Ghost::assume_new());
    let io=Peer{queued:VecDeque::new(),current:Vec::new(),trace:Rc::new(RefCell::new(Trace::default())),
                mode:Mode::Ordinary,pending:None,client:None};
    bridge::enroll(provider,io,ExampleHandler(Rc::new(RefCell::new(0))))
}

struct Supply {
    appointments:VecDeque<Option<usize>>,
    asked:Rc<RefCell<Vec<usize>>>,
}
impl Factory<ExampleCap> for Supply {
    fn serve(&mut self,owner:usize)->Option<ExampleCap> {
        self.asked.borrow_mut().push(owner);
        self.appointments.pop_front().flatten().map(fresh)
    }
}

fn origin_cases() {
    let mut stop=Forward::new(Some(Stage::Challenge));
    let mut empty=Setup::<ExampleCap,Supply>::new(None).router();
    let mut commands: Vec<_>=[Operation::Start,Operation::Connect,Operation::Submit,Operation::Complete,Operation::StopDispose]
        .into_iter().map(Command::Public).collect();
    commands.push(Command::Ask{address:usize::MAX,owner:3});
    commands.push(Command::Relay{slot:0,owner:3});
    let out=public_batch(&mut empty,&commands,&mut stop);
    assert!(matches!(out.as_slice(),[Effect::Public(Operation::Start),Effect::Public(Operation::Connect),
        Effect::Public(Operation::Submit),Effect::Public(Operation::Complete),Effect::Public(Operation::StopDispose),
        Effect::NoFactoryReturn,Effect::NoEndpoint]));
    assert!(public_batch(&mut empty,&[],&mut stop).is_empty());
    let asked=Rc::new(RefCell::new(vec![]));
    let supply=Supply{appointments:vec![None,Some(42),Some(3),Some(3)].into(),asked:asked.clone()};
    let mut port=Setup::new(Some((19,supply))).router();
    let ask=|address|Command::Ask{address,owner:3};
    let relay=|slot,owner|Command::Relay{slot,owner};
    assert!(matches!(act(&mut port,ask(18),&mut stop),Effect::NoFactoryReturn));
    assert!(asked.borrow().is_empty());
    assert!(matches!(act(&mut port,ask(19),&mut stop),Effect::NoFactoryReturn));
    assert!(matches!(act(&mut port,ask(19),&mut stop),Effect::NoFactoryReturn));
    assert!(matches!(act(&mut port,ask(19),&mut stop),Effect::Allocated(0)));
    assert!(matches!(act(&mut port,ask(19),&mut stop),Effect::Allocated(1)));
    assert_eq!(asked.borrow().as_slice(),[3,3,3,3]);
    assert!(matches!(act(&mut port,relay(0,42),&mut stop),Effect::NoEndpoint));
    for i in [1,0] {
        assert!(matches!(act(&mut port,relay(i,3),&mut stop),Effect::Entered(End::Stopped(Stage::Challenge))));
        assert!(matches!(act(&mut port,relay(i,3),&mut stop),Effect::NoEndpoint));
    }
    assert_eq!(port.admit_external(fresh(3)),Some(2));
    assert!(matches!(act(&mut port,relay(2,3),&mut stop),Effect::Entered(End::Stopped(Stage::Challenge))));
    assert!(matches!(act(&mut port,relay(2,3),&mut stop),Effect::NoEndpoint));
}
