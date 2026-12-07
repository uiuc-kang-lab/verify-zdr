//! On one ordered TCP direction, a peer can observe a prefix before the
//! sender has returned. Account for earlier queued bytes before attributing
//! any part of that prefix to the selected receipt send.
use vstd::prelude::*;
use super::{Checkpoint, RawPort, ApplicationRoute, TrafficOracle, PublicProjection, Digest, Primitives,
    Handler, SecondReply, Ledger, Sessions, client};
use super::original_recipient::Writers;
use super::receipt_tcp_projection::{self as tcp, Transfer};
use owned_application::PrivatePort;

verus! {
pub struct Offer {
    pub address: usize,
    pub length: usize,
    operand: Ghost<Seq<u8>>,
}
impl Offer {
    pub closed spec fn label(&self) -> usize { self.address }
    pub closed spec fn extent(&self) -> usize { self.length }
    pub closed spec fn bytes(&self) -> Seq<u8> { self.operand@ }
    pub open spec fn describes(&self, label: usize, window: Option<(bool, Seq<u8>)>) -> bool {
        self.label() == label && window == Some((false, self.bytes())) && self.extent() == self.bytes().len() > 0
    }

    /// 'prior' is the sender's whole accepted prefix in the same direction.
    /// The selected call is the sole source of later bytes up to this cut.
    pub open spec fn possible(&self, prior: Seq<u8>, peer: Seq<u8>, count: nat) -> bool {
        count <= self.bytes().len() && peer.is_prefix_of(prior + self.bytes().take(count as int))
    }
    pub open spec fn minimum(prior: Seq<u8>, peer: Seq<u8>) -> nat {
        if peer.len() > prior.len() { (peer.len() - prior.len()) as nat } else { 0 }
    }

    /// All and only the TCP counts compatible with the observed peer prefix.
    /// This characterizes ordered-byte accounting, without assigning kernel probabilities.
    pub proof fn interval(&self, prior: Seq<u8>, peer: Seq<u8>, count: nat)
        ensures self.possible(prior, peer, count) == (
            peer.is_prefix_of(prior + self.bytes()) && Self::minimum(prior, peer) <= count <= self.bytes().len()),
    {
        let operand = self.bytes();
        let full = prior + operand;
        let sent = prior + operand.take(count as int);
        if count <= operand.len() {
            assert(sent =~= full.take((prior.len() + count) as int));
            if peer.is_prefix_of(sent) {
                assert forall|i: int| 0 <= i < peer.len() implies (#[trigger] peer[i]) == full[i] by {
                    assert(peer[i] == sent[i]);
                }
            }
            if peer.is_prefix_of(full) && Self::minimum(prior, peer) <= count {
                assert(peer.len() <= sent.len());
                assert forall|i: int| 0 <= i < peer.len() implies (#[trigger] peer[i]) == sent[i] by {
                    assert(peer[i] == full[i]);
                }
            }
        }
    }

    /// The bytes that must have come from this call begin after every earlier byte.
    pub proof fn attributable(&self, prior: Seq<u8>, peer: Seq<u8>, count: nat)
        requires self.possible(prior, peer, count),
        ensures ({
            let at = if prior.len() < peer.len() { prior.len() } else { peer.len() };
            let need = Self::minimum(prior, peer);
            &&& need <= count
            &&& peer.skip(at as int) == self.bytes().take(need as int)
        }),
    {
        self.interval(prior, peer, count);
        let need = Self::minimum(prior, peer);
        let at = if prior.len() < peer.len() { prior.len() } else { peer.len() };
        let full = prior + self.bytes();
        assert forall|i: int| 0 <= i < need implies
            #[trigger] peer.skip(at as int)[i] == self.bytes().take(need as int)[i] by {
            assert(peer[at+i] == full[at+i]);
        }
        assert(peer.skip(at as int) =~= self.bytes().take(need as int));
    }

    /// Apply the same cut to the actual typed writer return. A positive
    /// attributable prefix rules out a zero or errno return under TCP prefix custody.
    pub proof fn on_return(&self, prior: Seq<u8>, peer: Seq<u8>, ret: Transfer)
        requires self.extent() == self.bytes().len() > 0,
            ret.exact(self.label(), Some((false, self.bytes()))),
            peer.is_prefix_of(prior + ret.bytes@),
        ensures self.possible(prior, peer, ret.bytes.len() as nat),
            Self::minimum(prior, peer) <= ret.bytes.len(),
            peer.len() > prior.len() ==> (ret.raw matches mixed_receipt::RawWrite::Bytes(n)
                && Self::minimum(prior, peer) <= n),
    {
        match ret.raw {
            mixed_receipt::RawWrite::Bytes(_) => {},
            mixed_receipt::RawWrite::Error(_) => { assert(ret.bytes@ =~= self.bytes().take(0)); },
        }
        self.interval(prior, peer, ret.bytes.len() as nat);
    }
}

/// Instantiate the peer-cut interval at a returned write of either typed observer.
/// The TCP prefix is the separately supplied receiver evidence. The writer's
/// address, operand and byte count come from the verified source trace.
pub proof fn returned_round<A>(trace: super::general_receipt_observer::Trace<A>, i: int,
    prior: Seq<u8>, peer: Seq<u8>) -> (o: Offer)
    requires trace.valid(), 0 <= i < trace.rows().len(),
        trace.rows()[i].raw matches Some(mixed_receipt::Return::Write{..}),
        peer.is_prefix_of(prior + trace.rows()[i].raw.unwrap().physical()),
    ensures ({
        let x=trace.rows()[i]; let n=x.raw.unwrap().physical().len();
        &&& x.wire.is_some() && o.describes(x.wire.unwrap(), x.window)
        &&& o.possible(prior, peer, n)
        &&& Offer::minimum(prior, peer) <= n <= o.extent()
        &&& peer.skip(if prior.len() < peer.len() {prior.len() as int} else {peer.len() as int})
            == o.bytes().take(Offer::minimum(prior, peer) as int)
    }),
{
    let x=trace.rows()[i];
    assert(trace.legal(i));
    let r=x.raw.unwrap();
    match r {
        mixed_receipt::Return::Write { address, offered, raw, bytes } => {
            let o=Offer { address, length: offered, operand: Ghost(x.window.unwrap().1) };
            let transfer=Transfer { address, offered, raw, bytes };
            assert(transfer.exact(address, x.window));
            o.on_return(prior, peer, transfer);
            o.attributable(prior, peer, bytes.len() as nat);
            o
        }
        _ => { assert(false); arbitrary() }
    }
}

// Inspect the selected source without advancing it. Observing a pending native
// call additionally requires its entry (or the corresponding execution prefix).
pub fn v2_offer<'p,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>(
    app:&Sessions<'p,C,N,R,H,P>, label:usize,
) -> (out:Option<Offer>)
    requires app.valid(),
    ensures out.is_some() == tcp::offered(app.receipt_window(label)).is_some(),
        out matches Some(o) ==> o.describes(label, app.receipt_window(label)),
{
    let length = tcp::v2_offer(app,label)?;
    Some(Offer { address: label, length, operand: Ghost(app.receipt_window(label).unwrap().1) })
}

pub fn original_offer<'b,G:TrafficOracle,J:PublicProjection,D:Digest,X:Primitives,A:Handler>(
    writers:&Writers<'b>, ledger:&mut Ledger<'b,G,J,D,X,A>, label:usize,
) -> (out:Option<Offer>) where G::Reply:SecondReply
    requires writers.valid(), old(ledger).valid(),
    ensures final(ledger).valid(), final(ledger).base().view() == old(ledger).base().view(),
        final(ledger).log() == old(ledger).log(),
        out.is_some() == tcp::offered(writers.window(old(ledger),label)).is_some(),
        out matches Some(o) ==> o.describes(label, writers.window(old(ledger),label)),
{
    let ghost window = writers.window(ledger,label);
    let length = tcp::original_offer(writers,ledger,label)?;
    Some(Offer { address: label, length, operand: Ghost(window.unwrap().1) })
}
}
