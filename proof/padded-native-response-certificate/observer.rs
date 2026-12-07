//! The first returned response-header receive in the native observer projection.
use crate::{adaptive_law as law, agreement as timing, envelope as env, supported};
use vstd::prelude::*;

verus! {

pub struct Head {
    pub address: nat,
    pub ordinal: nat,
    pub before: u64,
    pub after: u64,
    pub bytes: Seq<u8>,
    pub payload: nat,
}

pub open spec fn valid(h: Head) -> bool {
    h.before <= h.after && h.bytes.len() == 4
    && 1 <= h.payload <= 61470
    && h.payload == h.bytes[0] as nat * 16777216 + h.bytes[1] as nat * 65536
        + h.bytes[2] as nat * 256 + h.bytes[3] as nat
}

pub struct Observation {
    pub address: nat,
    pub ordinal: nat,
    pub demand: nat,
    pub entry: u64,
    pub sample: u64,
    pub received: Option<Seq<u8>>,
}

pub struct Cursor {
    pub address: nat,
    pub ordinal: nat,
    pub have: Seq<u8>,
    pub next_demand: nat,
    pub forwarded: nat,
}

// One returned call from the upstream observer. The relay has yet to send
// the response towards the honest client. This poll has no private delivery.
pub open spec fn reply(h: Head, returned: bool) -> env::Reply<Observation, ()> {
    env::Reply {
        host: Observation {
            address: h.address, ordinal: h.ordinal, demand: 4, entry: h.before, sample: h.after,
            received: if returned { Some(h.bytes) } else { None },
        },
        environment: (),
    }
}

pub open spec fn cursor(h: Head, returned: bool) -> Cursor {
    Cursor {
        address: h.address,
        ordinal: if returned { h.ordinal + 1 } else { h.ordinal },
        have: if returned { h.bytes } else { Seq::empty() },
        next_demand: if returned { h.payload } else { 4 },
        forwarded: 0,
    }
}

pub open spec fn window(h: Head) -> timing::Window {
    timing::Window { earliest: h.before, latest: Some(h.after) }
}

pub open spec fn row(h: Head, at: u64) -> env::Row<Cursor, Observation, ()> {
    let returned = timing::ready(Some(at), h.after);
    (cursor(h, returned), reply(h, returned))
}

pub open spec fn sampled(h: Head, at: u64) -> timing::Sample<Observation, ()> {
    timing::Sample { now: h.after, window: window(h), returned: Some(at),
        pending: reply(h, false), done: reply(h, true) }
}

pub open spec fn fact(l: Head, r: Head, lt: u64, rt: u64, success: bool)
    -> timing::Fact<Observation, ()> {
    timing::Fact {
        left: sampled(l, lt), right: sampled(r, rt),
        cases: timing::Cases { pp: true, pr: true, rp: true, rr: true },
        successor_supported: success,
    }
}

// This system represents only the single archived observer poll and stops
// at its returned cursor. The original protocol state is outside the scope
// of this cursor relation.
pub type History = env::History<(), Observation, ()>;

pub open spec fn system(l: Head, r: Head, lt: u64, rt: u64) ->
    env::System<Cursor, Cursor, (), Observation, ()> {
    env::System {
        left: |_: Cursor, _: History, _: ()| seq![row(l, lt)],
        right: |_: Cursor, _: History, _: ()| seq![row(r, rt)],
        pair: |_: Cursor, _: Cursor, _: History, _: ()| seq![(row(l, lt), row(r, rt))],
        support: |x: Cursor, y: Cursor, _: History| x == y,
        allowed: |h: env::HostView<(), Observation>, _: ()| h.len() == 0,
    }
}

pub proof fn observed_row(h: Head, at: u64)
    requires valid(h), timing::describes(window(h), Some(at)),
    ensures ({
        let (next, returned) = row(h, at);
        &&& returned.host.address == h.address
        &&& returned.host.ordinal == h.ordinal
        &&& returned.host.entry == h.before && returned.host.sample == h.after
        &&& returned.host.demand == 4 && returned.host.received == Some(h.bytes)
        &&& next.address == h.address && next.ordinal == h.ordinal + 1
        &&& next.have == h.bytes && next.next_demand == h.payload && next.forwarded == 0
    }),
{}

pub proof fn observed_pair(l: Head, r: Head, lt: u64, rt: u64)
    requires valid(l), valid(r), timing::describes(window(l), Some(lt)),
        timing::describes(window(r), Some(rt)),
    ensures ({
        let s = system(l, r, lt, rt);
        let rows = (row(l, lt), row(r, rt));
        let f = fact(l, r, lt, rt, rows.0.0 == rows.1.0);
        &&& timing::credible(s, (), seq![], rows, f)
        &&& timing::credit(Some(f)) <==> (rows.0.1 == rows.1.1 && rows.0.0 == rows.1.0)
        &&& timing::credit(Some(f)) ==> supported::retain(s.support, seq![], env::paired((), rows))
    }),
{
    observed_row(l, lt);
    observed_row(r, rt);
    let rows = (row(l, lt), row(r, rt));
    let f = fact(l, r, lt, rt, rows.0.0 == rows.1.0);
    let s = system(l, r, lt, rt);
    if timing::credit(Some(f)) {
        timing::covered_poll(s, (), seq![], rows, f);
    }
}

proof fn one_pair<L, R>(l: L, r: R)
    ensures law::columns(seq![l], seq![r], seq![(l, r)], 1),
{
    reveal_with_fuel(law::sum, 2);
    let left = seq![l];
    let right = seq![r];
    let pair = seq![(l, r)];
    assert(left.drop_last() =~= seq![]);
    assert(right.drop_last() =~= seq![]);
    assert(pair.drop_last() =~= seq![]);
}

pub proof fn qualified_poll(l: Head, r: Head, lt: u64, rt: u64)
    requires valid(l), valid(r), timing::describes(window(l), Some(lt)),
        timing::describes(window(r), Some(rt)), row(l, lt) == row(r, rt),
    ensures ({
        let s = system(l, r, lt, rt);
        env::normalized(s, 1) && supported::certificate(s, 1, |_: nat| 1nat, 1)
    }),
{
    reveal_with_fuel(law::sum, 2);
    observed_pair(l, r, lt, rt);
    let s = system(l, r, lt, rt);
    let left = row(l, lt);
    let right = row(r, rt);
    let lc = env::ticket((), left);
    let rc = env::ticket((), right);
    let both = env::paired((), (left, right));
    one_pair(lc, rc);
    assert(both == (lc, rc));
    assert forall|x: Cursor, y: Cursor, h: History, a: ()|
        #[trigger] env::columns_at(s, x, y, h, a, 1) by {
        assert(env::tickets((s.left)(x, h, a), a) =~= seq![lc]);
        assert(env::tickets((s.right)(y, h, a), a) =~= seq![rc]);
        assert(env::pairs((s.pair)(x, y, h, a), a) =~= seq![both]);
    }
    assert forall|x: Cursor, y: Cursor, h: History, a: ()| h.len() < 1
        && (s.support)(x, y, h) && (s.allowed)(env::host_view(h), a)
        implies #[trigger] supported::kept(s.support, h, env::pairs((s.pair)(x, y, h, a), a)) >= 1 by {
        let rows = env::pairs((s.pair)(x, y, h, a), a);
        assert(h =~= seq![]);
        assert(rows =~= seq![both]);
        assert(rows.drop_last() =~= seq![] && rows.last() == both);
        assert(supported::retain(s.support, h, both));
    }
}

} // verus!
