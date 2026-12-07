//! The reduction's index of first flights already output by its initiator oracle.
#[path = "query_driver.rs"]
pub mod query_driver;

use query_driver::{Action, Call, Command, Driver, Input};
use vstd::prelude::*;

verus! {

pub type Key = [u8; 32];

#[derive(Clone, Copy)]
pub struct FirstFlight {
    pub key: Key,
    pub tag: [u8; 16],
}

pub trait HandshakeOracle {
    type Reply: Copy;
    spec fn exchanges(&self) -> Seq<(Call, FirstFlight, Option<Self::Reply>)>;

    // The ordered successful public outputs of this particular game instance.
    spec fn outputs(&self) -> Seq<(Call, FirstFlight)>;

    fn first(&mut self, call: Call) -> (output: Option<FirstFlight>)
        requires call.channel == Input::InitiatorFirst,
        ensures final(self).exchanges() == old(self).exchanges(),
            final(self).outputs() == match output {
                Some(flight) => old(self).outputs().push((call, flight)),
                None => old(self).outputs(),
            };

    fn respond(&mut self, call: Call, peer: FirstFlight) -> (reply: Option<Self::Reply>)
        requires call.channel == Input::ResponderFlight,
        ensures final(self).outputs() == old(self).outputs(),
            final(self).exchanges() == old(self).exchanges().push((call, peer, reply));
}

pub struct Routed<R> {
    pub call: Call,
    pub matched: bool,
    pub reply: Option<R>,
}

pub trait PublicProjection {
    spec fn class(key: Key) -> Key;
    fn project(key: Key) -> (result: Key)
        ensures result == Self::class(key);
}

pub open spec fn member<P: PublicProjection>(
    outputs: Seq<(Call, FirstFlight)>, context: usize, peer: Key,
) -> bool {
    exists|j: int| 0 <= j < outputs.len() && #[trigger] outputs[j].0.context == context
        && P::class(outputs[j].1.key)@ == P::class(peer)@
}

struct Row {
    context: usize,
    class: Key,
}

pub enum FirstResult {
    Refused,
    Silent(Call),
    Published(Call, FirstFlight),
}

pub struct FlightHistory<G: HandshakeOracle, P: PublicProjection> {
    driver: Driver,
    game: G,
    rows: Vec<Row>,
    projection: std::marker::PhantomData<P>,
}

fn same_class(a: &Key, b: &Key) -> (equal: bool)
    ensures equal == (a@ == b@),
{
    let mut i = 0;
    while i < 32
        invariant i <= 32, forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases 32 - i,
    {
        if a[i] != b[i] { return false; }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

impl<G: HandshakeOracle, P: PublicProjection> FlightHistory<G, P> {
    pub closed spec fn outputs(&self) -> Seq<(Call, FirstFlight)> { self.game.outputs() }
    pub closed spec fn exchanges(&self) -> Seq<(Call, FirstFlight, Option<G::Reply>)> { self.game.exchanges() }
    pub open spec fn distinct_attempts(outputs: Seq<(Call, FirstFlight)>) -> bool {
        forall|i: int, j: int| 0 <= i < j < outputs.len() ==>
            #[trigger] outputs[i].0.session != #[trigger] outputs[j].0.session
    }

    pub closed spec fn valid(&self) -> bool {
        &&& self.driver.valid()
        &&& Self::distinct_attempts(self.outputs())
        &&& forall|i: int| 0 <= i < self.outputs().len() ==> {
            let call = #[trigger] self.outputs()[i].0;
            call.channel == Input::InitiatorFirst && self.driver.spent(call.channel, call.session)
        }
        &&& self.exchanges().len() == self.driver.queries(Input::ResponderFlight)
        &&& self.rows.len() <= self.driver.queries(Input::InitiatorFirst)
        &&& self.index_matches_outputs()
    }

    closed spec fn index_matches_outputs(&self) -> bool {
        &&& self.rows.len() == self.outputs().len()
        &&& forall|i: int| 0 <= i < self.rows.len() ==> {
            let row = #[trigger] self.rows@[i];
            &&& row.context == self.outputs()[i].0.context
            &&& row.class == P::class(self.outputs()[i].1.key)
        }
    }
    pub closed spec fn attempt_limit(&self) -> nat { self.driver.attempt_limit() }

    pub closed spec fn epoch_limit(&self) -> nat { self.driver.epoch_limit() }

    pub closed spec fn permitted(&self, input: Input, id: usize) -> bool { self.driver.permitted(input, id) }

    pub fn new(game: G, epochs: usize, attempts: usize) -> (s: Self)
        requires game.outputs().len() == 0, game.exchanges().len() == 0,
        ensures s.valid(), s.outputs().len() == 0, s.exchanges().len() == 0, s.attempt_limit() == attempts, s.epoch_limit() == epochs,
    {
        Self { driver: Driver::new(epochs, attempts), game, rows: Vec::new(), projection: std::marker::PhantomData }
    }

    // All other operations may change scheduling eligibility, never the output history.
    pub fn control(&mut self, cmd: Command) -> (action: Action)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).exchanges() == old(self).exchanges(), final(self).outputs() == old(self).outputs(),
            final(self).attempt_limit() == old(self).attempt_limit(),
            final(self).epoch_limit() == old(self).epoch_limit(),
            !(action matches Action::Forward(call) && (call.channel == Input::InitiatorFirst || call.channel == Input::ResponderFlight)),
    {
        match cmd {
            Command::Ask(Input::InitiatorFirst, _) | Command::Ask(Input::ResponderFlight, _) => Action::Refused,
            _ => self.driver.step(cmd),
        }
    }

    pub fn first(&mut self, attempt: usize) -> (result: FirstResult)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).attempt_limit() == old(self).attempt_limit(),
            final(self).epoch_limit() == old(self).epoch_limit(),
            final(self).exchanges() == old(self).exchanges(),
            (result is Refused) == !old(self).permitted(Input::InitiatorFirst, attempt),
            final(self).outputs() == match result {
                FirstResult::Published(call, flight) => old(self).outputs().push((call, flight)),
                _ => old(self).outputs(),
            },
            match result {
                FirstResult::Published(call, _) | FirstResult::Silent(call) =>
                    call.channel == Input::InitiatorFirst && call.session == attempt,
                FirstResult::Refused => true,
            },
    {
        let action = self.driver.step(Command::Ask(Input::InitiatorFirst, attempt));
        let Action::Forward(call) = action else { return FirstResult::Refused };
        let Some(flight) = self.game.first(call) else { return FirstResult::Silent(call) };
        proof {
            assert forall|i: int| 0 <= i < old(self).outputs().len()
                implies #[trigger] old(self).outputs()[i].0.session != attempt by {
                let prior = old(self).outputs()[i].0;
                assert(old(self).driver.spent(prior.channel, prior.session));
            }
        }
        let class = P::project(flight.key);
        self.rows.push(Row { context: call.context, class });
        FirstResult::Published(call, flight)
    }

    // Classify at the responder input, before process1, message delivery or feedback.
    // The result is for the reduction. A hit supplies no client ID or authorization.
    pub fn responder(&mut self, context: usize, peer: FirstFlight) -> (decision: Option<Routed<G::Reply>>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).outputs() == old(self).outputs(),
            final(self).attempt_limit() == old(self).attempt_limit(),
            final(self).epoch_limit() == old(self).epoch_limit(),
            decision.is_some() == old(self).permitted(Input::ResponderFlight, context),
            match decision {
                Some(r) => r.call.channel == Input::ResponderFlight && r.call.context == context
                    && r.matched == member::<P>(old(self).outputs(), context, peer.key)
                    && final(self).exchanges() == old(self).exchanges().push((r.call, peer, r.reply)),
                None => final(self).exchanges() == old(self).exchanges(),
            },
    {
        let action = self.driver.step(Command::Ask(Input::ResponderFlight, context));
        let Action::Forward(call) = action else { return None };
        let matched = self.contains(context, peer.key);
        let reply = self.game.respond(call, peer);
        Some(Routed { call, matched, reply })
    }

    fn contains(&self, context: usize, peer: Key) -> (hit: bool)
        requires self.index_matches_outputs(),
        ensures hit == member::<P>(self.outputs(), context, peer),
    {
        let class = P::project(peer);
        let mut i = 0;
        while i < self.rows.len()
            invariant i <= self.rows.len(), self.index_matches_outputs(), class == P::class(peer),
                forall|j: int| 0 <= j < i && #[trigger] self.outputs()[j].0.context == context
                    ==> P::class(self.outputs()[j].1.key)@ != class@,
            decreases self.rows.len() - i,
        {
            let row = &self.rows[i];
            if row.context == context && same_class(&row.class, &class) {
                assert(self.outputs()[i as int].0.context == context);
                assert(P::class(self.outputs()[i as int].1.key)@ == P::class(peer)@);
                assert(member::<P>(self.outputs(), context, peer));
                return true;
            }
            i += 1;
        }
        false
    }

    // One projection at each publication and one at each forwarded responder input.
    pub proof fn projection_budget(&self)
        requires self.valid(),
        ensures self.outputs().len() + self.exchanges().len()
            <= query_driver::client_cap(self.epoch_limit(), self.attempt_limit()) + self.epoch_limit(),
    {
        self.driver.channel_cap(Input::InitiatorFirst);
        self.driver.channel_cap(Input::ResponderFlight);
    }

    pub proof fn storage_bound(&self)
        requires self.valid(),
        ensures self.outputs().len() <= self.attempt_limit(), Self::distinct_attempts(self.outputs()),
    {
        self.driver.channel_cap(Input::InitiatorFirst);
    }
}
}
