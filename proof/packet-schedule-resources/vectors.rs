#[allow(dead_code)]
mod fixture {
    include!("application_scheduler_vectors.rs");
    use application_scheduler::{PublicStep, Quota, Scheduled};

    // Independent backend witness. The counters in the scheduler never consult this list.
    struct Game {
        inputs: Rc<RefCell<Vec<Call>>>,
        fail_finish: bool,
    }
    impl HandshakeOracle for Game {
        type Reply = FirstFlight;
        fn first(&mut self, call: Call) -> Option<FirstFlight> {
            self.inputs.borrow_mut().push(call);
            (call.session != 1).then_some(FirstFlight { key:[call.session as u8;32], tag:[1;16] })
        }
        fn respond(&mut self, call: Call, _: FirstFlight) -> Option<FirstFlight> {
            self.inputs.borrow_mut().push(call);
            (call.context == 0).then_some(FirstFlight { key:[77;32], tag:[3;16] })
        }
    }
    impl TrafficOracle for Game {
        fn apply(&mut self, call: Call, input: In) -> Out {
            self.inputs.borrow_mut().push(call);
            match input {
                In::Finish(_) if self.fail_finish => Out::Silent,
                In::Finish(_) => Out::FinishOk,
                In::Request(v,_) | In::Response(v,_) => Out::Ciphertext([v,vec![7;16]].concat()),
                In::ReceiveRequest(_) => Out::Silent,
                In::ReceiveResponse(v) => Out::Receipt(TestDigest::digest(&v)),
            }
        }
    }

    const PORTS: [&str;7] = ["c_N_init_recv", "c_N_init_send_config", "c_N_resp_recv",
        "c_N_resp_send_config", "c_config_initiator", "c_init2resp_recv", "c_resp2init_recv"];

    struct Run {
        q: Quota<Game,Identity,TestDigest>,
        inputs: Rc<RefCell<Vec<Call>>>,
    }
    impl Run {
        fn new(quotas: [usize;7], horizon: Option<usize>, fail_finish: bool) -> Self {
            let inputs = Rc::new(RefCell::new(Vec::new()));
            let game = Game { inputs:inputs.clone(), fail_finish };
            Self { q:Quota::new(game,2,3,quotas,horizon), inputs }
        }
        fn tick(&mut self, op: Scheduled) -> Option<PublicStep<FirstFlight>> {
            let previous = self.inputs.borrow().len();
            let output = self.q.tick(op);
            let seen = self.inputs.borrow();
            assert!(seen.len() <= previous + usize::from(output.is_some()));
            let mut counts = [0;7];
            for call in seen.iter() {
                let i = PORTS.iter().position(|p| *p == call.channel.port_name()).unwrap();
                counts[i] += 1;
            }
            assert_eq!(counts,self.q.counts());
            output
        }
        fn run(&mut self, op: Scheduled) -> PublicStep<FirstFlight> { self.tick(op).unwrap() }
        fn setup(&mut self, cmd: Command) -> Action {
            let PublicStep::Setup(result) = self.run(Scheduled::Setup(cmd)) else { panic!() };
            result
        }
        fn enable(&mut self, ch: Input, id: usize) {
            assert!(matches!(self.setup(Command::Ask(ch,id)), Action::Forward(_)));
            assert_eq!(self.setup(Command::Feedback(ch,id,Feedback::Output)),Action::Recorded);
        }
        fn enroll(&mut self, all: bool) {
            self.enable(Input::Start,0);
            for ctx in 0..if all {2} else {1} {
                assert_eq!(self.setup(Command::Epoch),Action::Enrolled(ctx));
                self.enable(Input::Context,ctx);
                self.enable(Input::Prologue,ctx);
                assert!(matches!(self.run(Scheduled::Open(ctx)),PublicStep::Applied(true)));
            }
            let contexts: &[usize] = if all { &[0,1,1] } else { &[0] };
            for (id,ctx) in contexts.iter().enumerate() {
                assert_eq!(self.setup(Command::Attempt(*ctx)),Action::Enrolled(id));
            }
        }
        fn published(&mut self, id:usize, flush:bool) -> Vec<u8> {
            assert!(matches!(self.run(Scheduled::Initiate(id)),PublicStep::Initiate(Publication::Started(_, _))));
            let mut out = Vec::new();
            while let Some(n) = self.q.read().next_write(Client,id) {
                let PublicStep::FirstWrite(SendResult::Bytes(b)) =
                    self.run(Scheduled::WriteFirst(id,FirstTransfer::Progress(n.min(9)))) else { panic!() };
                out.extend(b);
            }
            assert!(matches!(self.run(Scheduled::FirstFlush(id,flush)),PublicStep::Applied(true)));
            out
        }
        fn response(&mut self, ctx:usize, wire:&[u8], expect:bool) {
            let mut i = 0;
            assert!(matches!(self.run(Scheduled::Respond(ctx)),PublicStep::Respond(None)));
            while let Some(n) = self.q.read().next_read(Server,ctx) {
                let end = i + n.min(8);
                self.run(Scheduled::ReadFirst(ctx,FirstTransfer::Progress(&wire[i..end])));
                i = end;
            }
            assert_eq!(i,wire.len());
            let PublicStep::Respond(Some(result)) = self.run(Scheduled::Respond(ctx)) else { panic!() };
            assert_eq!(result.reply.is_some(),expect);
        }
        fn outgoing(&mut self, side: Side) -> Vec<u8> {
            let mut out = Vec::new();
            while let Some(n) = self.q.read().next_write(side,0) {
                let event = Event::Write(Transfer::Progress(n.min(11)));
                let PublicStep::Application(Outcome::Bytes(bytes)) =
                    self.run(Scheduled::Application(side,0,event)) else { panic!() };
                out.extend(bytes);
            }
            self.run(Scheduled::Application(side,0,Event::Flush(true)));
            out
        }
        fn incoming(&mut self, side:Side, wire:&[u8]) {
            let mut i = 0;
            while let Some(n) = self.q.read().next_read(side,0) {
                self.run(Scheduled::Application(side,0,Event::Dispatch));
                let end = i + n.min(7);
                self.run(Scheduled::Application(side,0,Event::Read(Transfer::Progress(&wire[i..end]))));
                i = end;
            }
            assert_eq!(i,wire.len());
            self.run(Scheduled::Application(side,0,Event::Dispatch));
        }
    }

    pub fn mixed(failed: bool) -> [usize;7] {
        let mut h = Run::new([9;7],None,failed);
        h.enroll(true);
        assert!(matches!(h.run(Scheduled::Initiate(99)),PublicStep::Initiate(Publication::Refused)));
        let first = h.published(0,true);
        assert!(matches!(h.run(Scheduled::Initiate(1)),PublicStep::Initiate(Publication::Silent(_))));
        let other = h.published(2,false);
        h.response(1,&other,false);
        h.response(0,&first,true);
        assert_eq!(h.q.counts(),[0,0,0,0,3,2,0]);
        let second = h.outgoing(Server);
        h.incoming(Client,&second);
        if failed {
            assert_eq!(h.q.read().status(Client,0),Position::Application(Stage::Closed));
            return h.q.counts();
        }
        h.run(Scheduled::Application(Client,0,Event::SendLength(17)));
        let request = h.outgoing(Client);
        h.incoming(Server,&request);
        assert_eq!(h.q.counts(),[0,1,1,0,3,2,1]);
        h.run(Scheduled::Application(Server,0,Event::SendLength(10)));
        let response = h.outgoing(Server);
        h.incoming(Client,&response);
        h.run(Scheduled::Application(Client,0,Event::ReceiptDecision(true)));
        let receipt = h.outgoing(Client);
        h.incoming(Server,&receipt);
        assert_eq!(h.q.read().status(Server,0),Position::Application(Stage::Done));
        h.q.counts()
    }

    pub fn stops() {
        let mut horizon = Run::new([9;7],Some(2),false);
        horizon.enable(Input::Start,0);
        assert!(horizon.tick(Scheduled::Setup(Command::Epoch)).is_none());
        assert!(horizon.tick(Scheduled::Open(0)).is_none());
        assert_eq!(horizon.q.counts(),[0;7]);
        let mut h = Run::new([0,0,0,0,1,1,0],None,false);
        h.enroll(false);
        let first = h.published(0,true);
        h.response(0,&first,true);
        let second = h.outgoing(Server);
        assert!(!second.is_empty());
        let mut offset = 0;
        while let Some(n) = h.q.read().next_read(Client,0) {
            h.run(Scheduled::Application(Client,0,Event::Read(Transfer::Progress(&second[offset..offset+n]))));
            offset += n;
        }
        assert_eq!(offset,second.len());
        assert!(h.tick(Scheduled::Application(Client,0,Event::Dispatch)).is_none());
        assert!(h.tick(Scheduled::Setup(Command::Epoch)).is_none());
        assert_eq!(h.q.counts(),[0,0,0,0,1,1,0]);
    }
}
fn main() {
    assert_eq!(fixture::mixed(false),[1,1,1,1,3,2,1]);
    assert_eq!(fixture::mixed(true),[0,0,0,0,3,2,1]);
    fixture::stops();
    println!("complete [1,1,1,1,3,2,1]; failed-finish [0,0,0,0,3,2,1]; quota-stop [0,0,0,0,1,1,0]; command-stop [0,0,0,0,0,0,0]");
}
