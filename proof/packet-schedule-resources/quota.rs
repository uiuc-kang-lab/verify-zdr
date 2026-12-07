// Appended in the original Scheduler module.
verus! {

pub open spec fn may_append(before: Seq<Call>, after: Seq<Call>, port: Option<Input>) -> bool {
    before == after || (after.len() > 0 && after == before.push(after.last())
                        && Some(after.last().channel) == port)
}

pub open spec fn eligible(event: &Event, position: Position) -> Option<Input> {
    use application_frame::Phase;
    match (event,position) {
        (Event::Dispatch, Position::Application(Stage::Reading(Phase::SecondFlight))) => Some(Input::InitiatorFinish),
        (Event::Dispatch, Position::Application(Stage::Reading(Phase::Request))) => Some(Input::ResponderReceive),
        (Event::Dispatch, Position::Application(Stage::Reading(Phase::Response))) => Some(Input::InitiatorReceive),
        (Event::SendRecord(_,_) | Event::SendLength(_), Position::Application(Stage::RequestInput)) => Some(Input::InitiatorSend),
        (Event::SendRecord(_,_) | Event::SendLength(_), Position::Application(Stage::ResponseInput)) => Some(Input::ResponderSend),
        _ => None,
    }
}

impl<G:TrafficOracle,P:PublicProjection,H:Digest> Scheduler<G,P,H> where G::Reply: SecondReply {
    pub open spec fn potential(&self, op: &Scheduled) -> Option<Input> {
        match op {
            Scheduled::Initiate(_) => Some(Input::InitiatorFirst),
            Scheduled::Respond(_) => Some(Input::ResponderFlight),
            Scheduled::Application(side,id,event) => eligible(event,self.position(*side,*id)),
            _ => None,
        }
    }

    fn next_port(&self, op: &Scheduled) -> (ch: Option<Input>)
        requires self.valid(),
        ensures ch == self.potential(op), ch matches Some(c) ==> first::flight_history::query_driver::traffic(c),
    {
        use application_frame::Phase;
        match op {
            Scheduled::Initiate(_) => Some(Input::InitiatorFirst),
            Scheduled::Respond(_) => Some(Input::ResponderFlight),
            Scheduled::Application(side,id,event) => match (event,self.status(*side,*id)) {
                (Event::Dispatch, Position::Application(Stage::Reading(Phase::SecondFlight))) => Some(Input::InitiatorFinish),
                (Event::Dispatch, Position::Application(Stage::Reading(Phase::Request))) => Some(Input::ResponderReceive),
                (Event::Dispatch, Position::Application(Stage::Reading(Phase::Response))) => Some(Input::InitiatorReceive),
                (Event::SendRecord(_,_) | Event::SendLength(_), Position::Application(Stage::RequestInput)) => Some(Input::InitiatorSend),
                (Event::SendRecord(_,_) | Event::SendLength(_), Position::Application(Stage::ResponseInput)) => Some(Input::ResponderSend),
                _ => None,
            },
            _ => None,
        }
    }
}

pub open spec fn covered(log:Seq<Call>, limits:[usize;7]) -> bool {
    forall|ch:Input| first::flight_history::query_driver::traffic(ch) ==>
        #[trigger] first::flight_history::query_driver::calls(log,ch) <= limits@[first::flight_history::ordinal(ch) as int]
}

proof fn count_length(log:Seq<Call>,ch:Input)
    ensures first::flight_history::query_driver::calls(log,ch) <= log.len(),
    decreases log.len(),
{
    if log.len() > 0 { count_length(log.drop_last(),ch); }
}

/// The same public return type as the ordinary operation selected by Scheduled.
pub enum PublicStep<R> {
    Setup(Action), Initiate(Publication), FirstWrite(SendResult), Applied(bool),
    Respond(Option<Routed<R>>), Application(Outcome),
}

impl<G:TrafficOracle,P:PublicProjection,H:Digest> Scheduler<G,P,H> where G::Reply: SecondReply {
    fn perform_observed(&mut self, op: Scheduled) -> (out: PublicStep<G::Reply>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).same_capacity(old(self)),
            may_append(old(self).ledger(),final(self).ledger(),old(self).potential(&op)),
    {
        match op {
            Scheduled::Setup(cmd) => PublicStep::Setup(self.setup(cmd)),
            Scheduled::Initiate(id) => PublicStep::Initiate(self.initiate(id)),
            Scheduled::WriteFirst(id,t) => PublicStep::FirstWrite(self.write_first(id,t)),
            Scheduled::FirstFlush(id,ok) => PublicStep::Applied(self.first_flush(id,ok)),
            Scheduled::Open(id) => PublicStep::Applied(self.open_responder(id)),
            Scheduled::ReadFirst(id,t) => PublicStep::Applied(self.read_first(id,t)),
            Scheduled::Respond(id) => PublicStep::Respond(self.respond(id)),
            Scheduled::Application(side,id,event) => PublicStep::Application(self.step(side,id,event)),
        }
    }
}

/// A scheduler owned for the entire experiment. Exhaustion latches before calling perform.
pub struct Quota<G:TrafficOracle,P:PublicProjection,H:Digest> where G::Reply: SecondReply {
    scheduler: Scheduler<G,P,H>,
    limits: [usize;7],
    stopped: bool,
    remaining: Option<usize>,
    initial: Ghost<Option<usize>>,
}

impl<G:TrafficOracle,P:PublicProjection,H:Digest> Quota<G,P,H> where G::Reply: SecondReply {
    pub closed spec fn log(&self) -> Seq<Call> { self.scheduler.ledger() }
    pub closed spec fn quotas(&self) -> [usize;7] { self.limits }
    pub closed spec fn stopped(&self) -> bool { self.stopped }
    pub closed spec fn machine(&self) -> Scheduler<G,P,H> { self.scheduler }
    pub closed spec fn horizon(&self) -> Option<usize> { self.initial@ }
    pub closed spec fn left(&self) -> Option<usize> { self.remaining }
    pub open spec fn valid(&self) -> bool {
        &&& self.machine().valid() && covered(self.log(),self.quotas())
        &&& match (self.horizon(),self.left()) {
            (None,None) => true,
            (Some(total),Some(left)) => self.log().len() + left <= total,
            _ => false,
        }
    }

    pub fn new(game:G,epochs:usize,attempts:usize,limits:[usize;7],commands:Option<usize>) -> (q:Self)
        requires game.outputs().len()==0, game.exchanges().len()==0, game.applications().len()==0,
        ensures q.valid(), q.log().len()==0, q.quotas()==limits, !q.stopped(),
            q.horizon()==commands, q.left()==commands,
            q.machine().capacity(Side::Server)==epochs, q.machine().capacity(Side::Client)==attempts,
    {
        Quota { scheduler:Scheduler::new(game,epochs,attempts), limits, stopped:false, remaining:commands, initial:Ghost(commands) }
    }

    pub fn tick(&mut self, op:Scheduled) -> (out: Option<PublicStep<G::Reply>>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).quotas()==old(self).quotas(),
            out.is_some() == !final(self).stopped(), final(self).horizon()==old(self).horizon(),
            final(self).machine().same_capacity(&old(self).machine()),
            out.is_none() ==> final(self).left()==old(self).left(),
            out.is_some() && old(self).left().is_some() ==>
                final(self).left().is_some() && final(self).left().unwrap() + 1 == old(self).left().unwrap(),
            out.is_none() ==> final(self).machine()==old(self).machine(),
            old(self).stopped() ==> out.is_none(),
            out.is_some() ==> may_append(old(self).log(),final(self).log(),old(self).machine().potential(&op)),
            out.is_none() && !old(self).stopped() && old(self).left()!=Some(0) ==> (old(self).machine().potential(&op) matches Some(ch)
                && first::flight_history::query_driver::calls(old(self).log(),ch)
                    == old(self).quotas()@[first::flight_history::ordinal(ch) as int]),
    {
        if self.stopped { return None; }
        if self.remaining == Some(0) {
            self.stopped = true;
            return None;
        }
        if let Some(ch) = self.scheduler.next_port(&op) {
            let counts = self.counts();
            let i = first::flight_history::port(ch);
            assert(counts@[i as int] == first::flight_history::query_driver::calls(self.log(),ch));
            if counts[i] >= self.limits[i] {
                self.stopped = true;
                return None;
            }
        }
        if let Some(left) = self.remaining {
            self.remaining = Some(left - 1);
        }
        let result = self.scheduler.perform_observed(op);
        proof {
            let before = old(self).log();
            let after = self.log();
            if before != after {
                assert(after.drop_last() =~= before);
                assert forall|ch:Input| first::flight_history::query_driver::traffic(ch) implies
                    #[trigger] first::flight_history::query_driver::calls(after,ch)
                        <= self.quotas()@[first::flight_history::ordinal(ch) as int] by {
                    assert(first::flight_history::query_driver::calls(before,ch)
                        <= self.quotas()@[first::flight_history::ordinal(ch) as int]);
                }
            }
        }
        Some(result)
    }

    pub fn read(&self) -> (s: &Scheduler<G,P,H>)
        requires self.valid(), ensures *s == self.machine(), s.valid(),
    { &self.scheduler }

    pub fn counts(&self) -> (v:[usize;7])
        requires self.valid(),
        ensures forall|ch:Input| first::flight_history::query_driver::traffic(ch) ==>
            v@[first::flight_history::ordinal(ch) as int] == #[trigger] first::flight_history::query_driver::calls(self.log(),ch),
            forall|ch:Input| first::flight_history::query_driver::traffic(ch) ==> {
            let value = #[trigger] first::flight_history::query_driver::calls(self.log(),ch);
            &&& value <= self.quotas()@[first::flight_history::ordinal(ch) as int]
            &&& value <= first::flight_history::query_driver::cap(ch,self.machine().capacity(Side::Server),self.machine().capacity(Side::Client))
            &&& self.horizon().is_some() ==> value <= self.horizon().unwrap()
        },
    {
        let meter = self.scheduler.meter();
        proof {
            assert forall|ch:Input| first::flight_history::query_driver::traffic(ch) implies {
                let value = #[trigger] first::flight_history::query_driver::calls(self.log(),ch);
                &&& value <= self.quotas()@[first::flight_history::ordinal(ch) as int]
                &&& value <= first::flight_history::query_driver::cap(ch,self.machine().capacity(Side::Server),self.machine().capacity(Side::Client))
                &&& self.horizon().is_some() ==> value <= self.horizon().unwrap()
            } by {
                assert(meter.count(ch) == first::flight_history::query_driver::calls(self.log(),ch));
                count_length(self.log(),ch);
            }
        }
        meter.values()
    }
}
}
