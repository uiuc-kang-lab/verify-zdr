// Compare every command prefix with the exact addressed oracle submissions.
use query_driver::{bounded, dispatch, Action, Address, Call, Command, Driver, Feedback, Input, PublicQueue};
use Action::{Enrolled, Forward, Recorded, Refused};
use Command::{Ask, Attempt, Epoch, Feedback as Reply};
use Feedback::{Abandon, Leaked, Output};
use Input::*;

struct Schedule {
    driver: Driver,
    queue: PublicQueue,
    commands: Vec<Command>,
    expected: Vec<Call>,
    prefixes: usize,
    epochs: usize,
    attempts: usize,
}

impl Schedule {
    fn new(epochs: usize, attempts: usize) -> Self {
        Self {
            driver: Driver::new(epochs, attempts),
            queue: PublicQueue { calls: Vec::new() },
            commands: Vec::new(),
            expected: Vec::new(),
            prefixes: 0,
            epochs,
            attempts,
        }
    }

    fn step(&mut self, cmd: Command, expected: Action) {
        self.commands.push(cmd);
        let actual = dispatch(&mut self.driver, cmd, &mut self.queue);
        assert_eq!(actual, expected, "after {cmd:?}");
        if let Forward(call) = expected {
            self.expected.push(call);
        }
        assert_eq!(self.queue.calls, self.expected);
        assert_eq!(bounded(self.epochs, self.attempts, self.commands.len(), &self.commands), self.expected);
        self.prefixes += 1;
    }

    fn submit(&mut self, channel: Input, lane: usize, context: usize, session: usize,
              expected_port: &str, expected_address: Address) {
        let call = Call { channel, context, session };
        assert_eq!(call.channel.port_name(), expected_port);
        assert_eq!(call.address(), expected_address);
        self.step(Ask(channel, lane), Forward(call));
    }
}

fn zero() -> usize {
    let mut s = Schedule::new(0, usize::MAX);
    s.step(Epoch, Refused);
    s.step(Attempt(0), Refused);
    s.step(Ask(InitiatorFirst, 0), Refused);
    s.step(Ask(Context, 0), Refused);
    s.submit(Start, 0, 0, 0, "c_start", Address::Root);
    s.step(Reply(Start, 0, Output), Recorded);
    s.step(Ask(Start, 0), Refused);
    assert!(bounded(0, usize::MAX, 0, &s.commands).is_empty());
    // Refused commands consume the command budget too.
    assert!(bounded(0, usize::MAX, 4, &s.commands).is_empty());
    assert_eq!(bounded(0, usize::MAX, 5, &s.commands), s.expected);
    s.prefixes
}

fn interleaved() -> usize {
    use Address::{Context as Ctx, Message, Root, Session};
    let mut s = Schedule::new(2, 2);
    s.step(Attempt(0), Refused);
    s.step(Epoch, Enrolled(0));
    s.step(Epoch, Enrolled(1));
    s.step(Epoch, Refused);
    s.step(Attempt(1), Enrolled(0));
    s.step(Attempt(0), Enrolled(1));
    s.step(Attempt(1), Refused);
    s.step(Ask(Context, 0), Refused);
    s.submit(Start, 0, 0, 0, "c_start", Root);
    s.step(Reply(Start, 0, Leaked), Refused);
    s.step(Reply(Start, 0, Output), Recorded);
    for i in [1, 0] {
        s.submit(Context, i, i, 0, "c_new_context", Ctx(i as u128 + 1));
        s.step(Reply(Context, i, Output), Recorded);
        s.submit(Prologue, i, i, 0, "c_public_prologue", Ctx(i as u128 + 1));
    }
    s.step(Reply(Prologue, 0, Output), Recorded);
    s.step(Ask(InitiatorFirst, 0), Refused); // Registered with context 1.
    s.submit(InitiatorFirst, 1, 0, 1, "c_config_initiator", Session(1, 2));
    s.step(Reply(Prologue, 1, Output), Recorded);
    s.submit(InitiatorFirst, 0, 1, 0, "c_config_initiator", Session(2, 1));
    s.step(Reply(InitiatorFirst, 1, Abandon), Recorded);
    s.step(Reply(InitiatorFirst, 1, Output), Refused);
    s.step(Ask(InitiatorFirst, 1), Refused);
    s.step(Ask(InitiatorFinish, 1), Refused);
    s.step(Reply(InitiatorFirst, 0, Output), Recorded);
    s.submit(InitiatorFinish, 0, 1, 0, "c_resp2init_recv", Session(2, 1));
    s.submit(ResponderFlight, 0, 0, 0, "c_init2resp_recv", Session(1, 1));
    s.submit(ResponderFlight, 1, 1, 0, "c_init2resp_recv", Session(2, 1));
    s.step(Reply(ResponderFlight, 0, Leaked), Recorded);
    s.step(Ask(ResponderReceive, 0), Refused);
    s.step(Reply(ResponderFlight, 1, Output), Recorded);
    s.step(Ask(ResponderSend, 1), Refused);
    s.submit(ResponderReceive, 1, 1, 0, "c_N_resp_recv", Message(2, 1, 1));
    s.step(Reply(ResponderReceive, 1, Output), Refused); // No game acknowledgement.
    s.step(Ask(ResponderReceive, 1), Refused);
    s.submit(ResponderSend, 1, 1, 0, "c_N_resp_send_config", Message(2, 1, 1));
    s.step(Reply(InitiatorFinish, 0, Output), Recorded);
    s.submit(InitiatorSend, 0, 1, 0, "c_N_init_send_config", Message(2, 1, 1));
    s.step(Ask(InitiatorReceive, 0), Refused);
    s.step(Reply(InitiatorSend, 0, Output), Recorded);
    s.submit(InitiatorReceive, 0, 1, 0, "c_N_init_recv", Message(2, 1, 1));
    s.step(Reply(InitiatorReceive, 0, Output), Recorded);
    s.step(Reply(InitiatorReceive, 0, Output), Refused);
    s.step(Ask(ResponderFlight, usize::MAX), Refused);
    assert_eq!(s.queue.calls.len(), 14);
    s.prefixes
}

fn zero_attempts() -> usize {
    use Address::{Context as Ctx, Root, Session};
    let mut s = Schedule::new(1, 0);
    s.step(Epoch, Enrolled(0));
    s.step(Attempt(0), Refused);
    s.submit(Start, 0, 0, 0, "c_start", Root);
    s.step(Reply(Start, 0, Output), Recorded);
    s.submit(Context, 0, 0, 0, "c_new_context", Ctx(1));
    s.step(Reply(Context, 0, Output), Recorded);
    s.submit(Prologue, 0, 0, 0, "c_public_prologue", Ctx(1));
    s.step(Reply(Prologue, 0, Output), Recorded);
    s.step(Ask(InitiatorFirst, 0), Refused);
    s.submit(ResponderFlight, 0, 0, 0, "c_init2resp_recv", Session(1, 1));
    s.step(Reply(ResponderFlight, 0, Leaked), Recorded);
    s.step(Ask(ResponderSend, 0), Refused);
    s.prefixes
}

fn main() {
    println!("{{\"zero_epochs_prefixes\":{},\"interleaved_prefixes\":{},\"zero_attempts_prefixes\":{}}}",
             zero(), interleaved(), zero_attempts());
}
