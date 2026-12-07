// Appended in the defining flight_history module, next to the owned game and driver.
verus! {

pub enum In {
    Finish(FirstFlight),
    Request(Vec<u8>, bool),
    Response(Vec<u8>, bool),
    ReceiveRequest(Vec<u8>),
    ReceiveResponse(Vec<u8>),
}

impl In {
    pub open spec fn channel_spec(&self) -> Input {
        match self {
            In::Finish(_) => Input::InitiatorFinish,
            In::Request(_, _) => Input::InitiatorSend,
            In::Response(_, _) => Input::ResponderSend,
            In::ReceiveRequest(_) => Input::ResponderReceive,
            In::ReceiveResponse(_) => Input::InitiatorReceive,
        }
    }

    fn channel(&self) -> (ch: Input)
        ensures ch == self.channel_spec(), ch != Input::InitiatorFirst, ch != Input::ResponderFlight,
    {
        match self {
            In::Finish(_) => Input::InitiatorFinish,
            In::Request(_, _) => Input::InitiatorSend,
            In::Response(_, _) => Input::ResponderSend,
            In::ReceiveRequest(_) => Input::ResponderReceive,
            In::ReceiveResponse(_) => Input::InitiatorReceive,
        }
    }
}

pub enum Out { FinishOk, Ciphertext(Vec<u8>), Receipt([u8; 32]), Silent }

impl Out {
    pub open spec fn phase(&self, ch: Input) -> query_driver::AppPhase {
        if ch == Input::ResponderReceive { query_driver::AppPhase::Pending }
        else if self is Silent { query_driver::AppPhase::Closed }
        else { query_driver::AppPhase::Open }
    }

    pub open spec fn allowed(&self, ch: Input) -> bool {
        match self {
            Out::FinishOk => ch == Input::InitiatorFinish,
            Out::Ciphertext(_) => ch == Input::InitiatorSend || ch == Input::ResponderSend,
            Out::Receipt(_) => ch == Input::InitiatorReceive,
            Out::Silent => true,
        }
    }
}

pub struct AppResult { pub call: Call, pub output: Out }

// Application sends and receives use counter zero. The boolean in each send
// input is the game's use_original choice, independent of the hidden arm.
pub trait TrafficOracle: HandshakeOracle {
    fn apply(&mut self, call: Call, input: In) -> (output: Out)
        requires call.channel == input.channel_spec(),
        ensures final(self).outputs() == old(self).outputs(),
            final(self).exchanges() == old(self).exchanges(),
            final(self).applications() == old(self).applications().push((call, input, output)),
            output.allowed(call.channel);
}

pub open spec fn exact_transition(
    before: Seq<(Call, In, Out)>, after: Seq<(Call, In, Out)>,
    permitted: bool, label: Call, spent: bool, id: usize, input: In, result: Option<AppResult>,
) -> bool {
    &&& result.is_some() == permitted
    &&& match result {
        None => after == before,
        Some(r) => {
            &&& spent && r.call == label && r.call.channel == input.channel_spec()
            &&& query_driver::lane(r.call) == id
            &&& r.output.allowed(r.call.channel)
            &&& after == before.push((r.call, input, r.output))
        },
    }
}

impl<G: HandshakeOracle, P: PublicProjection> FlightHistory<G, P> {
    pub closed spec fn applications(&self) -> Seq<(Call, In, Out)> { self.game.applications() }
    pub closed spec fn application_label(&self, ch: Input, id: usize) -> Call { self.driver.label(ch, id) }
    pub closed spec fn application_phase(&self, ch: Input, id: usize) -> query_driver::AppPhase { self.driver.application_phase(ch,id) }
    pub closed spec fn application_spent(&self, ch: Input, id: usize) -> bool { self.driver.spent(ch, id) }
}

impl<G: TrafficOracle, P: PublicProjection> FlightHistory<G, P> {
    pub fn application(&mut self, id: usize, input: In) -> (result: Option<AppResult>)
        requires old(self).valid(),
        ensures final(self).valid(),
            (result matches Some(r) ==> final(self).application_phase(input.channel_spec(), id) == r.output.phase(input.channel_spec())), final(self).outputs() == old(self).outputs(),
            final(self).exchanges() == old(self).exchanges(),
            final(self).attempt_limit() == old(self).attempt_limit(),
            final(self).epoch_limit() == old(self).epoch_limit(),
            exact_transition(old(self).applications(), final(self).applications(),
                old(self).permitted(input.channel_spec(), id), old(self).application_label(input.channel_spec(), id),
                final(self).application_spent(input.channel_spec(), id), id, input, result),
    {
        let ch = input.channel();
        let action = self.driver.step(Command::Ask(ch, id));
        let Action::Forward(call) = action else { return None; };
        let output = self.game.apply(call, input);
        if !matches!(ch, Input::ResponderReceive) {
            let feedback = if matches!(output, Out::Silent) {
                query_driver::Feedback::Abandon
            } else {
                query_driver::Feedback::Output
            };
            let ack = self.driver.step(Command::Feedback(ch, id, feedback));
            assert(ack == Action::Recorded);
        }
        Some(AppResult { call, output })
    }
}
}
