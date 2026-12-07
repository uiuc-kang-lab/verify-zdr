// Appended to flight_history next to its private driver and game.
verus! {
pub type ApplicationLog = Seq<(Call, In, Out)>;

pub open spec fn on_port(log: ApplicationLog, ch: Input, id: Option<usize>) -> nat
    decreases log.len(),
{
    if log.len() == 0 { 0 } else {
        let call = log.last().0;
        on_port(log.drop_last(), ch, id)
            + if call.channel == ch && (id.is_none() || id == Some(query_driver::lane(call))) { 1nat } else { 0 }
    }
}

pub open spec fn on_side(log: ApplicationLog, client: bool, id: Option<usize>) -> nat
    decreases log.len(),
{
    if log.len() == 0 { 0 } else {
        let call = log.last().0;
        on_side(log.drop_last(),client,id)
            + if query_driver::client(call.channel) == client && (id.is_none() || id == Some(query_driver::lane(call))) { 1nat } else { 0 }
    }
}

pub open spec fn typed(log: ApplicationLog) -> bool {
    forall|i: int| 0 <= i < log.len() ==> (#[trigger] log[i]).0.channel == log[i].1.channel_spec()
}

// Control commands may spend a slot without submitting a game input. A game
// record always has a matching spent slot, including when the game stays silent.
spec fn charged(d: Driver, log: ApplicationLog) -> bool {
    &&& typed(log)
    &&& forall|ch: Input| #[trigger] on_port(log,ch,None) <= d.queries(ch)
    &&& forall|ch: Input, i: usize| #[trigger] on_port(log,ch,Some(i)) <= if d.spent(ch,i) { 1nat } else { 0 }
}

proof fn charge_submission(prev: Driver, next: Driver, log: ApplicationLog, call: Call, data: In, out: Out)
    requires charged(prev,log), next.retains(&prev), call.channel == data.channel_spec(),
        !prev.spent(call.channel,query_driver::lane(call)), next.spent(call.channel,query_driver::lane(call)),
        forall|ch: Input| #[trigger] next.queries(ch) == prev.queries(ch) + if call.channel == ch { 1nat } else { 0 },
    ensures charged(next, log.push((call,data,out))),
{
    let rows = log.push((call,data,out));
    assert(rows.drop_last() =~= log);
    assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] rows[i]).0.channel == rows[i].1.channel_spec() by {
        if i < log.len() { assert(rows[i] == log[i]); }
    }
    assert forall|ch: Input| #[trigger] on_port(rows,ch,None) <= next.queries(ch) by {
        assert(on_port(log,ch,None) <= prev.queries(ch));
    }
    assert forall|ch: Input,i:usize| #[trigger] on_port(rows,ch,Some(i)) <= if next.spent(ch,i) { 1nat } else { 0 } by {
        assert(on_port(log,ch,Some(i)) <= if prev.spent(ch,i) { 1nat } else { 0 });
    }
}

proof fn split_ports(log: ApplicationLog, id: Option<usize>)
    requires typed(log),
    ensures
        on_side(log,true,id) == on_port(log,Input::InitiatorFinish,id) + on_port(log,Input::InitiatorSend,id)
            + on_port(log,Input::InitiatorReceive,id),
        on_side(log,false,id) == on_port(log,Input::ResponderReceive,id) + on_port(log,Input::ResponderSend,id),
        id.is_none() ==> log.len() == on_side(log,true,id) + on_side(log,false,id),
    decreases log.len(),
{
    if log.len() > 0 {
        let last = log.last();
        assert(last == log[log.len()-1]);
        assert forall|i: int| 0 <= i < log.drop_last().len() implies
            (#[trigger] log.drop_last()[i]).0.channel == log.drop_last()[i].1.channel_spec() by {
            assert(log.drop_last()[i] == log[i]);
        }
        split_ports(log.drop_last(),id);
        match last.1 { In::Request(_,_) | In::Response(_,_) | In::Finish(_) |
            In::ReceiveRequest(_) | In::ReceiveResponse(_) => {} }
    }
}

pub open spec fn within_budget(log: ApplicationLog, epochs: nat, attempts: nat, id: usize) -> bool {
    &&& log.len() <= 3 * query_driver::client_cap(epochs,attempts) + 2 * epochs
    &&& on_side(log,true,Some(id)) <= 3 && on_side(log,false,Some(id)) <= 2
    &&& forall|ch: Input| #[trigger] on_port(log,ch,Some(id)) <= 1
}

impl<G: HandshakeOracle, P: PublicProjection> FlightHistory<G,P> {
    pub proof fn application_budget(&self,id:usize)
        requires self.valid(),
        ensures within_budget(self.applications(),self.epoch_limit(),self.attempt_limit(),id),
    {
        let log = self.applications();
        split_ports(log,None);
        split_ports(log,Some(id));
        assert forall|ch: Input| #[trigger] on_port(log,ch,None)
            <= query_driver::cap(ch,self.epoch_limit(),self.attempt_limit()) by {
            self.driver.channel_cap(ch);
        }
    }
}
}
