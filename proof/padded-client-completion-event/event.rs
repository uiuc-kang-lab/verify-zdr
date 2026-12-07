//! Trusted client receipt completion, independent of service confirmation and caller output.
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy)]
pub enum Client {
    Waiting,
    ReceiptPending(bool),
    Completed(bool),
    Failed,
}

#[derive(Clone, Copy)]
pub enum Service {
    Pending,
    Confirmed,
    Refused,
}

pub open spec fn receipt(digest: Seq<u8>) -> Seq<u8> {
    seq![0u8, 0, 0, 32] + digest
}

pub open spec fn read(returned: bool, bytes: Seq<u8>, digest: Seq<u8>) -> Service {
    if !returned {
        Service::Pending
    } else if bytes == receipt(digest) {
        Service::Confirmed
    } else {
        Service::Refused
    }
}

// This classifier consumes bytes from the service's addressed FIFO read.
// Its return flag indicates local termination, rather than relay forwarding.
pub fn service_read(returned: bool, bytes: &[u8], digest: &[u8; 32]) -> (result: Service)
    ensures result == read(returned, bytes@, digest@),
{
    if !returned {
        return Service::Pending;
    }
    if bytes.len() != 36 || bytes[0] != 0 || bytes[1] != 0 || bytes[2] != 0 || bytes[3] != 32 {
        assert(bytes@ != receipt(digest@));
        return Service::Refused;
    }
    let mut i = 0;
    while i < 32
        invariant
            returned,
            0 <= i <= 32,
            bytes@.len() == 36,
            bytes@[0] == 0 && bytes@[1] == 0 && bytes@[2] == 0 && bytes@[3] == 32,
            forall|j: int| 0 <= j < i ==> bytes@[j + 4] == #[trigger] digest@[j],
        decreases 32 - i,
    {
        if bytes[i + 4] != digest[i] {
            assert(receipt(digest@)[i + 4] == digest@[i as int]);
            assert(bytes@ != receipt(digest@));
            assert(read(returned, bytes@, digest@) == Service::Refused);
            return Service::Refused;
        }
        i += 1;
    }
    assert(bytes@ =~= receipt(digest@));
    Service::Confirmed
}

#[derive(Clone, Copy)]
pub struct State {
    client: Client,
    service: Service,
    delivered: bool,
}

impl State {
    pub closed spec fn initial() -> Self {
        Self { client: Client::Waiting, service: Service::Pending, delivered: false }
    }

    pub fn new() -> (state: Self)
        ensures state == Self::initial(),
    {
        Self { client: Client::Waiting, service: Service::Pending, delivered: false }
    }

    pub closed spec fn client(self) -> Client { self.client }
    pub closed spec fn service(self) -> Service { self.service }
    pub closed spec fn delivered(self) -> bool { self.delivered }
}

#[derive(Clone, Copy)]
pub enum Action {
    // The decoder has authenticated the original response, matched the pending
    // request, and validated padding and status. The bit is private status OK.
    AuthenticatedDecoded(bool),
    DecodeFailed,
    // This notification comes from the original client-side receipt routine.
    LocalReceipt(bool),
    // The original service-side read has its own return on its own stream.
    ServiceReceipt(Service),
    // Conditions supplied by the existing trusted output path.
    PrivateOutput { recipient_authorized: bool, output_completed: bool },
    Other,
}

// The adapter returns this marker exclusively to the trusted client.
// There is no response content, status, or delivery permission in it.
#[derive(Clone, Copy)]
pub struct ClientCompletion {
    session: usize,
}

impl ClientCompletion {
    pub closed spec fn session(self) -> usize { self.session }
}

#[derive(Clone, Copy)]
pub struct PrivateEffects {
    pub completion: Option<ClientCompletion>,
    pub delivery: bool,
}

pub open spec fn silent() -> PrivateEffects {
    PrivateEffects { completion: None, delivery: false }
}

pub closed spec fn step(state: State, session: usize, action: Action) -> (State, PrivateEffects) {
    match action {
        Action::AuthenticatedDecoded(ok) if state.client is Waiting =>
            (State { client: Client::ReceiptPending(ok), ..state }, silent()),
        Action::DecodeFailed if state.client is Waiting =>
            (State { client: Client::Failed, ..state }, silent()),
        Action::LocalReceipt(wrote) => match state.client {
            Client::ReceiptPending(ok) if wrote =>
                (State { client: Client::Completed(ok), ..state },
                 PrivateEffects { completion: Some(ClientCompletion { session }), delivery: false }),
            Client::ReceiptPending(_) =>
                (State { client: Client::Failed, ..state }, silent()),
            _ => (state, silent()),
        },
        Action::ServiceReceipt(result) if state.service is Pending =>
            (State { service: result, ..state }, silent()),
        Action::PrivateOutput { recipient_authorized, output_completed }
            if state.client == Client::Completed(true) && recipient_authorized
                && output_completed && !state.delivered =>
            (State { delivered: true, ..state }, PrivateEffects { completion: None, delivery: true }),
        _ => (state, silent()),
    }
}

// Trusted code calls this after attributing the relevant return to the
// original enrolled session. An unbound address cannot affect any session.
pub fn apply(slots: &mut Vec<State>, session: usize, action: Action) -> (out: PrivateEffects)
    ensures ({
        if session < old(slots)@.len() {
            let (next, effects) = step(old(slots)@[session as int], session, action);
            final(slots)@ == old(slots)@.update(session as int, next) && out == effects
        } else {
            final(slots)@ == old(slots)@ && out == silent()
        }
    }),
{
    let mut out = PrivateEffects { completion: None, delivery: false };
    if session >= slots.len() {
        return out;
    }
    let mut state = slots[session];
    match action {
        Action::AuthenticatedDecoded(ok) => {
            if let Client::Waiting = state.client {
                state.client = Client::ReceiptPending(ok);
            }
        },
        Action::DecodeFailed => {
            if let Client::Waiting = state.client {
                state.client = Client::Failed;
            }
        },
        Action::LocalReceipt(wrote) => {
            if let Client::ReceiptPending(ok) = state.client {
                if wrote {
                    state.client = Client::Completed(ok);
                    out.completion = Some(ClientCompletion { session });
                } else {
                    state.client = Client::Failed;
                }
            }
        },
        Action::ServiceReceipt(result) => {
            if let Service::Pending = state.service {
                state.service = result;
            }
        },
        Action::PrivateOutput { recipient_authorized, output_completed } => {
            if let Client::Completed(true) = state.client {
                if recipient_authorized && output_completed && !state.delivered {
                    state.delivered = true;
                    out.delivery = true;
                }
            }
        },
        Action::Other => {},
    }
    slots.set(session, state);
    out
}

pub proof fn authority(state: State, session: usize, action: Action)
    ensures ({
        let (next, effects) = step(state, session, action);
        &&& effects.completion.is_some() <==>
            (state.client() is ReceiptPending && action == Action::LocalReceipt(true))
        &&& effects.completion.is_some() ==> effects.completion.unwrap().session() == session
        &&& effects.delivery <==> (state.client() == Client::Completed(true) && !state.delivered()
            && action == (Action::PrivateOutput { recipient_authorized: true, output_completed: true }))
        &&& effects.completion.is_some() ==> !effects.delivery && next.service() == state.service()
        &&& next.client() is ReceiptPending && !(state.client() is ReceiptPending)
            ==> (state.client() is Waiting && action is AuthenticatedDecoded)
        &&& action is ServiceReceipt ==> (next.client() == state.client() && next.delivered() == state.delivered())
        &&& !(action is ServiceReceipt) ==> next.service() == state.service()
        &&& next.service() is Confirmed && !(state.service() is Confirmed)
            ==> (state.service() is Pending && action == Action::ServiceReceipt(Service::Confirmed))
        &&& state.client() is Completed ==> next.client() == state.client()
        &&& state.delivered() ==> next.delivered()
    }),
{}

#[derive(Clone, Copy)]
pub struct Scheduled {
    pub session: usize,
    pub action: Action,
}

pub open spec fn at(slots: Seq<State>, event: Scheduled) -> (Seq<State>, PrivateEffects) {
    if event.session < slots.len() {
        let (next, effects) = step(slots[event.session as int], event.session, event.action);
        (slots.update(event.session as int, next), effects)
    } else {
        (slots, silent())
    }
}

pub proof fn separate_sessions(slots: Seq<State>, event: Scheduled, other: usize)
    requires other < slots.len(), other != event.session,
    ensures ({
        let (next, effects) = at(slots, event);
        next[other as int] == slots[other as int]
            && (effects.completion.is_some() ==> effects.completion.unwrap().session() != other)
    }),
{
    if event.session < slots.len() {
        authority(slots[event.session as int], event.session, event.action);
    }
}

pub open spec fn run(slots: Seq<State>, events: Seq<Scheduled>) -> (Seq<State>, Seq<PrivateEffects>)
    decreases events.len(),
{
    if events.len() == 0 {
        (slots, seq![])
    } else {
        let (prior, emissions) = run(slots, events.drop_last());
        let (next, effects) = at(prior, events.last());
        (next, emissions.push(effects))
    }
}

pub open spec fn count(log: Seq<PrivateEffects>, session: usize) -> nat
    decreases log.len(),
{
    if log.len() == 0 { 0 } else {
        count(log.drop_last(), session) + if log.last().completion matches Some(notice)
            && notice.session() == session { 1nat } else { 0nat }
    }
}

// Any sequence can be the reached prefix, including one ending during a
// pending local write or with an incomplete service read.
pub proof fn one_per_prefix(slots: Seq<State>, events: Seq<Scheduled>, session: usize)
    requires session < slots.len(),
    ensures ({
        let (next, log) = run(slots, events);
        &&& next.len() == slots.len()
        &&& count(log, session) + if slots[session as int].client() is Completed {1nat} else {0nat}
            == if next[session as int].client() is Completed {1nat} else {0nat}
    }),
    decreases events.len(),
{
    if events.len() > 0 {
        let prefix = events.drop_last();
        one_per_prefix(slots, prefix, session);
        let (prior, log) = run(slots, prefix);
        let event = events.last();
        let (next, effects) = at(prior, event);
        assert(log.push(effects).drop_last() =~= log);
        if event.session < prior.len() {
            let before = prior[event.session as int];
            authority(before, event.session, event.action);
            if event.session == session {
                match before.client {
                    Client::Waiting => {},
                    Client::ReceiptPending(_) => {},
                    Client::Completed(_) => {},
                    Client::Failed => {},
                }
            }
        }
    }
}

pub proof fn separate_outcomes(session: usize, digest: Seq<u8>)
    requires digest.len() == 32,
    ensures ({
        let (decoded, _) = step(State::initial(), session, Action::AuthenticatedDecoded(true));
        let (done, notice) = step(decoded, session, Action::LocalReceipt(true));
        let complete_wire = receipt(digest);
        let short = read(true, complete_wire.take(35), digest);
        let full = read(true, complete_wire, digest);
        let (refused, r) = step(done, session, Action::ServiceReceipt(short));
        let (confirmed_first, c) = step(decoded, session, Action::ServiceReceipt(full));
        &&& notice.completion.is_some() && notice.completion.unwrap().session() == session
        &&& done.client() is Completed && done.service() is Pending && !done.delivered()
        &&& refused.client() is Completed && refused.service() is Refused && r.completion.is_none()
        &&& confirmed_first.client() is ReceiptPending && confirmed_first.service() is Confirmed
        &&& c.completion.is_none() && !c.delivery
    }),
{
    assert(receipt(digest).len() == 36);
    assert(receipt(digest).take(35).len() == 35);
}

pub proof fn separate_output(session: usize)
    ensures ({
        let (valid, _) = step(State::initial(), session, Action::AuthenticatedDecoded(true));
        let (rejected, _) = step(State::initial(), session, Action::AuthenticatedDecoded(false));
        let (ready, a) = step(valid, session, Action::LocalReceipt(true));
        let (negative, b) = step(rejected, session, Action::LocalReceipt(true));
        let authorized = Action::PrivateOutput { recipient_authorized: true, output_completed: true };
        let stopped = Action::PrivateOutput { recipient_authorized: true, output_completed: false };
        let other_owner = Action::PrivateOutput { recipient_authorized: false, output_completed: true };
        let (released, effect) = step(ready, session, authorized);
        &&& a == b && a.completion.is_some() && !a.delivery
        &&& !step(negative, session, authorized).1.delivery
        &&& !step(ready, session, stopped).1.delivery
        &&& !step(ready, session, other_owner).1.delivery
        &&& effect.delivery && effect.completion.is_none() && released.service() is Pending
        &&& !step(released, session, authorized).1.delivery
    }),
{}

}
