// Exercise the verified router with two independently blocked service workers.
// The test implementation of PublicPort supplies rendezvous through channels.
#[allow(dead_code)]
mod workers {
    include!("../ideal-attestation/blocked_vectors.rs");

    use query_driver::{Action as Decision, Call, Command, Feedback, Input};
    use v2_mixed::{Action, forward::PublicPort, packet_environment as pe, scheduled};
    use scheduled::{Output, Packets};

    struct Port([Arm; 2]);
    impl PublicPort for Port {
        type Command = (usize, Option<Answer>);
        type Reply = Observation;
        type State = ();

        // These spec-only symbols are present in Verus's compiled trait metadata.
        // A runtime call into any of them invalidates this fixture.
        fn state(&self) { unreachable!("specification executed") }
        fn calls(&self) -> verus_builtin::nat { unreachable!("specification executed") }
        fn transition(_: (), _: Self::Command) -> ((), Observation) { unreachable!("specification executed") }

        fn dispatch(&mut self, (epoch, answer): Self::Command) -> Observation {
            let worker = &self.0[epoch];
            if let Some(answer) = answer {
                worker.commands.send(answer).unwrap();
            }
            worker.observations.recv().unwrap()
        }
    }

    #[derive(Debug, PartialEq, Eq)]
    enum Event { Service(usize, Observation), App(Decision, Option<Vec<u8>>) }

    struct Run {
        port: Port,
        driver: query_driver::Driver,
        queue: query_driver::PublicQueue,
        packets: Packets<pe::witness::Witness>,
        history: Vec<Event>,
    }

    impl Run {
        fn handshake(&mut self, id: usize, ack: Option<Answer>) -> &Observation {
            let size = self.queue.calls.len();
            let result = scheduled::dispatch(&mut self.port, &mut self.packets,
                &mut self.driver, &mut self.queue, Action::Handshake((id, ack)));
            assert_eq!(self.queue.calls.len(), size);
            let Output::Handshake(event) = result else { panic!("wrong responder route") };
            self.history.push(Event::Service(id, event));
            let Event::Service(_, event) = self.history.last().unwrap() else { unreachable!() };
            event
        }

        fn app(&mut self, command: Command) -> (Decision, Option<Vec<u8>>) {
            let size = self.queue.calls.len();
            let buffers = pe::arguments::Buffers {
                key: [31; 32], first: vec![17], second: vec![18], third: vec![19],
                original: true, counter: 0,
            };
            let result = scheduled::dispatch(&mut self.port, &mut self.packets,
                &mut self.driver, &mut self.queue, Action::Application((command, buffers)));
            let Output::Application(decision, reply) = result else { panic!("wrong packet route") };
            if let Decision::Forward(call) = decision {
                assert_eq!(&self.queue.calls[size..], &[call]);
            } else {
                assert_eq!(self.queue.calls.len(), size);
            }
            self.history.push(Event::App(decision, reply.clone()));
            (decision, reply)
        }

        // The first ReadPending has already been observed. Withhold the final
        // acknowledgement so this worker remains at its handshake boundary.
        fn finish_epoch(&mut self, id: usize) {
            let (input, output) = fixture::traffic(id);
            let mut reads = 1;
            let mut writes = 0;
            let mut ack = Answer::Byte(input[0]);
            loop {
                ack = match self.handshake(id, Some(ack)) {
                    Observation::ReadPending(_) => {
                        let b = input[reads]; reads += 1; Answer::Byte(b)
                    }
                    Observation::Written(b) => {
                        assert_eq!(Some(b), output.get(writes)); writes += 1; Answer::Continue
                    }
                    Observation::HandshakeBoundary => break,
                    Observation::WritePending(_) | Observation::Flush => Answer::Continue,
                    Observation::Returned => panic!("service returned before the handshake"),
                };
            }
            assert_eq!((reads, writes), (input.len(), output.len()));
        }
    }

    #[derive(Clone, Copy)]
    enum Cut { Stop, Fail, Both }

    fn exercise(candidate: bool, bit: bool, cut: Cut) -> Vec<Event> {
        let (driver, queue) = pe::start(2, 2);
        let mut run = Run {
            port: Port([start(candidate), start(candidate)]), driver, queue,
            packets: Packets::new(pe::witness::Witness::new(bit), vec![7; 10]),
            history: Vec::new(),
        };
        use Input::*;
        assert_eq!(run.handshake(0, None), &Observation::ReadPending(4));
        assert_eq!(run.handshake(1, None), &Observation::ReadPending(4));
        assert_eq!(run.app(Command::Ask(InitiatorSend, 0)), (Decision::Refused, None));
        let (action, reply) = run.app(Command::Ask(Start, 0));
        assert!(matches!(action, Decision::Forward(_)));
        let context = reply.unwrap()[0] as usize;
        assert_eq!(context, usize::from(bit));
        // The fixed packet bit influences which pending service the test resumes.
        match cut {
            Cut::Stop => (),
            Cut::Fail => assert_eq!(run.handshake(context, Some(Answer::Fail)), &Observation::Returned),
            Cut::Both => {
                run.finish_epoch(context);
                assert_eq!(run.app(Command::Feedback(Start, 0, Feedback::Output)).0, Decision::Recorded);
                for id in 0..=context {
                    assert_eq!(run.app(Command::Epoch).0, Decision::Enrolled(id));
                }
                assert_eq!(run.app(Command::Attempt(context)).0, Decision::Enrolled(0));
                for ch in [Context, Prologue, InitiatorFirst, InitiatorFinish, InitiatorSend,
                           InitiatorReceive, ResponderFlight, ResponderReceive, ResponderSend] {
                    let client = matches!(ch, InitiatorFirst | InitiatorFinish | InitiatorSend | InitiatorReceive);
                    let lane = if client { 0 } else { context };
                    let (action, reply) = run.app(Command::Ask(ch, lane));
                    assert_eq!(action, Decision::Forward(Call { channel: ch, context, session: 0 }));
                    if ch == ResponderReceive {
                        assert_eq!(reply, None);
                    } else {
                        let feedback = if reply.is_some() { Feedback::Output } else { Feedback::Abandon };
                        assert_eq!(run.app(Command::Feedback(ch, lane, feedback)).0, Decision::Recorded);
                    }
                    assert_eq!(run.app(Command::Ask(ch, lane)), (Decision::Refused, None));
                }
                assert_eq!(run.queue.calls.len(), 10);
                run.finish_epoch(1 - context);
            }
        }
        for worker in run.port.0 {
            drop(worker.commands);
            worker.worker.join().unwrap();
        }
        run.history
    }

    pub fn check_mixed_runs() {
        let mut service = 0;
        let mut application = 0;
        for bit in [false, true] {
            for cut in [Cut::Stop, Cut::Fail, Cut::Both] {
                let source = exercise(false, bit, cut);
                assert_eq!(source, exercise(true, bit, cut));
                for event in source {
                    match event { Event::Service(_, _) => service += 1, Event::App(_, _) => application += 1 }
                }
            }
        }
        println!("6 paired runs, {service} matched service observations, {application} matched scheduler observations");
    }
}
fn main() { workers::check_mixed_runs(); }
