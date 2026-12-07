// Inserted into the module that owns the actual game and its single-use driver.
verus! {

/// Lexical order of the seven #c_ names in the original two receive bounds.
pub open spec fn ordinal(ch: Input) -> nat {
    match ch {
        Input::InitiatorReceive => 0, Input::InitiatorSend => 1,
        Input::ResponderReceive => 2, Input::ResponderSend => 3,
        Input::InitiatorFirst => 4, Input::ResponderFlight => 5,
        Input::InitiatorFinish => 6, _ => 7,
    }
}

pub fn port(ch: Input) -> (i: usize)
    ensures i == ordinal(ch),
{
    match ch {
        Input::InitiatorReceive => 0, Input::InitiatorSend => 1,
        Input::ResponderReceive => 2, Input::ResponderSend => 3,
        Input::InitiatorFirst => 4, Input::ResponderFlight => 5,
        Input::InitiatorFinish => 6, _ => 7,
    }
}

proof fn unique_port(a: Input, b: Input)
    requires query_driver::traffic(a), ordinal(a) == ordinal(b),
    ensures a == b,
{
    match a { Input::InitiatorReceive | Input::InitiatorSend | Input::ResponderReceive |
        Input::ResponderSend | Input::InitiatorFirst | Input::ResponderFlight |
        Input::InitiatorFinish | Input::Start | Input::Context | Input::Prologue => {} }
    match b { Input::InitiatorReceive | Input::InitiatorSend | Input::ResponderReceive |
        Input::ResponderSend | Input::InitiatorFirst | Input::ResponderFlight |
        Input::InitiatorFinish | Input::Start | Input::Context | Input::Prologue => {} }
}

/// Only the seven machine integers survive proof erasure.
pub struct Meter {
    numbers: [usize; 7],
    calls: Ghost<Seq<Call>>,
}

impl Meter {
    pub closed spec fn history(&self) -> Seq<Call> { self.calls@ }
    pub closed spec fn count(&self, ch: Input) -> nat {
        if ordinal(ch) < 7 { self.numbers@[ordinal(ch) as int] as nat } else { 0 }
    }
    pub open spec fn exact(&self) -> bool {
        forall|ch: Input| #[trigger] self.count(ch) == query_driver::calls(self.history(), ch)
    }
    pub fn empty() -> (m: Self)
        ensures m.exact(), m.history().len() == 0, forall|ch:Input| #[trigger] m.count(ch) == 0,
    {
        Meter { numbers: [0;7], calls: Ghost(Seq::empty()) }
    }

    fn record(&mut self, call: Call)
        requires old(self).exact(), query_driver::traffic(call.channel),
            old(self).count(call.channel) < usize::MAX,
        ensures final(self).exact(), final(self).history() == old(self).history().push(call),
            forall|ch:Input| #[trigger] final(self).count(ch) == old(self).count(ch)
                + if ch == call.channel { 1nat } else { 0nat },
    {
        let slot = port(call.channel);
        self.numbers[slot] = self.numbers[slot] + 1;
        self.calls = Ghost(self.history().push(call));
        proof {
            assert(self.history().drop_last() =~= old(self).history());
            assert forall|ch:Input| #[trigger] self.count(ch) == old(self).count(ch)
                + if ch == call.channel { 1nat } else { 0nat } by {
                if ordinal(ch) == slot { unique_port(call.channel,ch); }
            }
        }
    }

    pub fn values(&self) -> (v: [usize;7])
        requires self.exact(),
        ensures forall|ch:Input| query_driver::traffic(ch) ==> v@[ordinal(ch) as int] == #[trigger] self.count(ch),
            forall|ch:Input| query_driver::traffic(ch) ==> v@[ordinal(ch) as int] == #[trigger] query_driver::calls(self.history(),ch),
    {
        proof {
            assert forall|ch:Input| query_driver::traffic(ch) implies self.numbers@[ordinal(ch) as int]
                == #[trigger] query_driver::calls(self.history(),ch) by {
                assert(self.count(ch) == query_driver::calls(self.history(),ch));
            }
        }
        self.numbers
    }
}

impl<G: HandshakeOracle,P: PublicProjection> FlightHistory<G,P> {
    pub closed spec fn ledger(&self) -> Seq<Call> { self.meter.history() }
    pub proof fn check_meter(&self,ch:Input)
        requires self.valid(),
        ensures query_driver::calls(self.ledger(),ch) <= query_driver::cap(ch,self.epoch_limit(),self.attempt_limit()),
    {
        assert(self.meter.count(ch) == query_driver::calls(self.ledger(),ch));
        self.driver.channel_cap(ch);
    }

    pub fn meter(&self) -> (m: &Meter)
        requires self.valid(),
        ensures m.history() == self.ledger(), m.exact(),
            forall|ch: Input| #[trigger] m.count(ch)
                <= query_driver::cap(ch,self.epoch_limit(),self.attempt_limit()),
    {
        proof {
            assert forall|ch: Input| #[trigger] self.meter.count(ch)
                <= query_driver::cap(ch,self.epoch_limit(),self.attempt_limit()) by {
                self.driver.channel_cap(ch);
            }
        }
        &self.meter
    }
}
}
