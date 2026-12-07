//! Coverage of the first reached honest response submission under a finite paired law.
//! The body choice is already fixed before the game's answer is known.
use crate::{Checkpoint, Order, Published};
use owned_application as real;
use real::causal_sizing::Decision;
use vstd::prelude::*;
use wire_origin::Log;

verus! {

pub ghost struct Trial<H: real::Checkpoint, K: Checkpoint> {
    pub source_order: real::Order,
    pub source_grant: Log,
    pub source_reply: real::Published<H>,
    pub decision: Decision,
    pub committed: Option<(Order, Log, Published<K>)>,
}

impl<H: real::Checkpoint, K: Checkpoint> Trial<H,K> {
    // The caller supplies the returned publication on each side at this deadline.
    // None also allows a strategy that chose a size but did not publish.
    pub open spec fn valid(self) -> bool {
        &&& self.source_reply.valid(self.source_order, self.source_grant)
        &&& self.source_order.socket() == self.decision.socket()
        &&& match self.committed {
            None => true,
            Some((order, grant, reply)) => {
                &&& reply.valid(order, grant)
                &&& order.socket() == self.decision.socket()
                &&& order.ep().response == self.source_order.ep().response
                &&& self.decision.body() == Some(order.prediction().response_body)
            },
        }
    }

    pub open spec fn hit(self) -> bool {
        match self.committed {
            None => false,
            Some((_, _, reply)) => reply.ciphertext().len() == self.source_reply.ciphertext().len(),
        }
    }

    pub open spec fn wire_length(self) -> nat { self.source_reply.ciphertext().len() }
    pub open spec fn cap(self) -> u32 { self.source_order.ep().response }

    pub proof fn published_hit(self)
        requires self.valid(), self.hit(),
        ensures self.decision.body().is_some(), ({
            let n = self.decision.body().unwrap();
            self.wire_length() == 26 + if n <= self.cap() { n as nat } else { self.cap() as nat }
        }),
    {
        let (o,g,r) = self.committed.unwrap();
        crate::socket_comparison::response_at_publication(self.source_order, self.source_reply,
            self.source_grant, o, r, g);
    }
}

// Construct the accounting row from the addressed active seats after a returned
// call. The parties may use different checkpoints and may have different results.
pub proof fn from_returns<C: confined_boundary::client::Primitives, H: real::Checkpoint, K: Checkpoint>(
    source: real::Work<H>, committed: Option<crate::Work<K>>, decision: Decision,
) -> (t: Trial<H,K>)
    requires source.valid::<C>(), source.response().is_some(), source.order().socket() == decision.socket(),
        committed matches Some(w) ==> w.valid::<C>() && w.response().is_some()
            && w.order().socket() == decision.socket() && w.order().ep().response == source.order().ep().response
            && decision.body() == Some(w.order().prediction().response_body),
    ensures t.valid(), t.decision == decision, t.source_reply == source.response().unwrap(),
        t.committed.is_some() == committed.is_some(),
        t.hit() == (committed matches Some(w) && w.response().unwrap().ciphertext().len()
            == source.response().unwrap().ciphertext().len()),
{
    Trial { source_order: source.order(), source_grant: source.grant().unwrap(),
        source_reply: source.response().unwrap(), decision,
        committed: match committed {
            Some(w) => Some((w.order(), w.grant().unwrap(), w.response().unwrap())),
            None => None,
        },
    }
}

// Two honest menus are equally likely within a pair. For overlap, both deadlines
// must have the same public address, negotiated cap and already chosen action.
// A shared public history and shared strategy coins are sufficient for that action.
pub ghost struct Pair<H: real::Checkpoint, K: Checkpoint> {
    pub a: Trial<H,K>, pub b: Trial<H,K>,
}

impl<H: real::Checkpoint, K: Checkpoint> Pair<H,K> {
    pub open spec fn overlap(self) -> bool {
        self.a.decision.socket() == self.b.decision.socket() &&
        self.a.cap() == self.b.cap() &&
        self.a.decision.body() == self.b.decision.body() &&
        self.a.wire_length() != self.b.wire_length()
    }

    pub proof fn different_lengths(self)
        requires self.a.valid(), self.b.valid(), self.overlap(),
        ensures !self.a.hit() || !self.b.hit(),
    {
        if self.a.hit() && self.b.hit() {
            self.a.published_hit();
            self.b.published_hit();
        }
    }
}

pub type Law<H,K> = Seq<(Pair<H,K>, nat)>;

pub open spec fn count<H: real::Checkpoint,K: Checkpoint>(rows: Law<H,K>,
    value: spec_fn(Pair<H,K>) -> nat) -> nat
    decreases rows.len(),
{
    if rows.len() == 0 { 0 } else {
        count(rows.drop_last(), value) + rows.last().1 * value(rows.last().0)
    }
}

pub open spec fn misses<H: real::Checkpoint,K: Checkpoint>(p: Pair<H,K>) -> nat {
    (if p.a.hit() { 0nat } else { 1nat }) + (if p.b.hit() { 0nat } else { 1nat })
}

pub open spec fn overlaps<H: real::Checkpoint,K: Checkpoint>(p: Pair<H,K>) -> nat {
    if p.overlap() { 1nat } else { 0nat }
}

// For positive total M, at least B/(2M) of the two-menu population fails to
// match the complete posted length. This is an internal coupling cost. A
// stopped environment sees a discrepancy only if its actual observation differs.
pub proof fn missed_mass<H: real::Checkpoint,K: Checkpoint>(rows: Law<H,K>)
    requires forall|i:int| 0 <= i < rows.len() ==> (#[trigger] rows[i]).0.a.valid() && rows[i].0.b.valid(),
    ensures count(rows, |p: Pair<H,K>| overlaps(p)) <= count(rows, |p: Pair<H,K>| misses(p)),
        count(rows, |p: Pair<H,K>| misses(p)) <= 2 * count(rows, |_: Pair<H,K>| 1nat),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prior = rows.drop_last();
        assert forall|i:int| 0 <= i < prior.len() implies
            (#[trigger] prior[i]).0.a.valid() && prior[i].0.b.valid() by { assert(prior[i] == rows[i]); }
        missed_mass(prior);
        let (p,w) = rows.last();
        let all = |_: Pair<H,K>| 1nat;
        let loss = |r: Pair<H,K>| misses(r);
        let both = |r: Pair<H,K>| overlaps(r);
        assert(count(rows, all) == count(prior, all) + w) by {
            assert(w * all(p) == w) by(nonlinear_arith) requires all(p) == 1;
        }
        assert(count(rows, loss) == count(prior, loss) + w * misses(p));
        assert(count(rows, both) == count(prior, both) + w * overlaps(p));
        if p.overlap() { p.different_lengths(); }
        if p.a.hit() {}
        if p.b.hit() {}
        assert(w * overlaps(p) <= w * misses(p) <= 2 * w) by(nonlinear_arith)
            requires overlaps(p) <= misses(p) <= 2;
    }
}
}
