//! Complete public observations for one nominated native response socket call.
use crate::{adaptive_law as law, envelope as env, supported};
use vstd::prelude::*;

verus! {

pub enum Call { RelayReceive, ClientSend }

pub struct Request {
    pub address: nat,
    pub ordinal: nat,
    pub call: Call,
    pub demand: nat,
}

pub struct Returned {
    pub after: u64,
    pub bytes: Seq<u8>,
}

pub struct Observation {
    pub request: Request,
    pub entry: u64,
    pub sample: u64,
    pub returned: Option<Returned>,
}

pub struct Stopped {
    pub address: nat,
    pub sample: u64,
    pub response: Option<Observation>,
}

pub type PublicReply<E> = env::Reply<Observation, Seq<E>>;
pub type Round<E> = env::Round<Request, Observation, Seq<E>>;

pub open spec fn reached(cut: Stopped, row: Observation) -> bool {
    &&& row.request.address == cut.address
    &&& row.sample == cut.sample
    &&& row.entry <= cut.sample
    &&& row.request.demand > 0
    &&& match row.returned {
        None => true,
        Some(ret) => row.entry <= ret.after && ret.after <= cut.sample
            && ret.bytes.len() <= row.request.demand
            && (row.request.call is ClientSend ==> ret.bytes.len() > 0),
    }
}

pub open spec fn project<E>(cut: Stopped, request: Request, licensed: bool) -> Option<PublicReply<E>> {
    match cut.response {
        Some(row) if licensed && row.request == request && reached(cut, row) =>
            Some(env::Reply { host: row, environment: Seq::empty() }),
        _ => None,
    }
}

pub open spec fn ticket<S, E>(successor: S, cut: Stopped, request: Request, licensed: bool)
    -> law::Ticket<S, Round<E>>
{
    (successor, match project::<E>(cut, request, licensed) {
        Some(reply) => Some(env::Round { action: request, reply }),
        None => None,
    })
}

pub proof fn exact<E>(cut: Stopped, row: Observation, request: Request)
    requires cut.response == Some(row), row.request == request, reached(cut, row),
    ensures
        project::<E>(cut, request, true) == Some(env::Reply { host: row, environment: Seq::empty() }),
        project::<E>(cut, request, false).is_none(),
{}

pub proof fn preserves_unavailable<E>(cut: Stopped, request: Request)
    requires cut.response matches None || cut.response.unwrap().request != request
        || !reached(cut, cut.response.unwrap()),
    ensures project::<E>(cut, request, true).is_none(),
{}

pub proof fn retention<L, R, E>(
    support: supported::Support<L, R, Round<E>>, history: Seq<Round<E>>,
    left: L, right: R, a: Stopped, b: Stopped, request: Request, la: bool, lb: bool,
)
    ensures supported::retain(support, history,
        (ticket(left, a, request, la), ticket(right, b, request, lb))) <==> ({
            match (a.response, b.response) {
                (Some(x), Some(y)) => la && lb && x.request == request
                    && x == y && reached(a, x) && reached(b, y)
                    && support(left, right, history.push(env::Round {
                        action: request, reply: env::Reply { host: x, environment: Seq::empty() },
                    })),
                _ => false,
            }
        }),
{}

} // verus!
