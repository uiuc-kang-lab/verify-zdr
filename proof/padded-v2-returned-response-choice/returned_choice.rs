//! The admitted production return supplies the original response preparation.
use crate::{addressed, common, dynamic, dynamic_emission as send, emission, ideal_sender as sender,
    interleaved as app, issued, machine as m, ordinary, raw_history, response_choice as response};
use confined_boundary::{composition, composition::{Handler, Transport}, effects::Hash, noise_nk::Primitives, Completion};
use roster::duplex::Frame;
use vstd::prelude::*;

verus! {

pub open spec fn from_encoder(
    request: Seq<u8>, produced: Seq<u8>, completion: Completion, record: Seq<u8>,
) -> bool {
    &&& request.len() >= 9
    &&& request.subrange(1, 9) == roster::stock::zero_id()
    &&& produced.len() == 61440
    &&& composition::response_for(request, produced, completion, record, 61440)
}

pub open spec fn stock_request<P: Primitives>(ready: issued::Ready<P>, wire: Seq<u8>) -> bool {
    match P::open_model(ready.transport().receive_key(), 0, Seq::empty(), wire.skip(4)) {
        Some(plain) => plain.len() == 13 + ready.request_limit()
            && plain.subrange(5, 13) == roster::stock::zero_id(),
        None => true,
    }
}

pub struct Returned<P: Primitives> {
    pending: issued::Pending<P>,
    record_length: usize,
    witness: Ghost<app::ResultRecord>,
    original_wire: Ghost<Seq<u8>>,
    enrolled_owner: Ghost<addressed::Address>,
}

impl<P: Primitives> Returned<P> {
    pub closed spec fn responder(&self) -> issued::Pending<P> { self.pending }
    pub closed spec fn length(&self) -> usize { self.record_length }
    pub closed spec fn result(&self) -> app::ResultRecord { self.witness@ }
    pub closed spec fn original_wire(&self) -> Seq<u8> { self.original_wire@ }
    pub closed spec fn owner(&self) -> addressed::Address { self.enrolled_owner@ }
    pub open spec fn request(&self) -> Seq<u8> { self.responder().opened_record() }

    pub closed spec fn originated(&self) -> bool {
        let r = self.result();
        &&& from_encoder(self.request(), r.produced, r.completion, r.record)
        &&& app::response_ok(self.request(), r)
    }
}

// The chosen endpoint's original open, admission, handler call and encoder
// are all left intact. A successful return is still before response sealing.
pub fn process_and_prepare<P: Primitives, H: Handler>(
    ready: issued::Ready<P>, Ghost(owner): Ghost<addressed::Address>, handler: &mut H, wire: &[u8],
    scratch: &mut [u8], request: &mut [u8], output: &mut [u8],
) -> (returned: Option<Returned<P>>)
    requires old(handler).ready(), ready.response_limit() == 61440, stock_request(ready, wire@),
    ensures
        final(handler).ready(),
        returned.is_none() ==> final(handler).calls() == old(handler).calls(),
        returned matches Some(witness) ==> ({
            let pending = witness.responder();
            let admitted = witness.request();
            let length = witness.length();
            let r = witness.result();
            let padded = pending.transport().received().last();
            &&& witness.original_wire() == wire@ && witness.owner() == owner
            &&& pending.valid() && pending.response_limit() == ready.response_limit()
            &&& P::open_model(ready.transport().receive_key(), 0, Seq::empty(), wire@.skip(4)) == Some(padded)
            &&& pending.transport().session() == ready.transport().session()
            &&& pending.transport().transcript() == ready.transport().transcript()
            &&& pending.transport().endpoint() == ready.transport().endpoint()
            &&& pending.transport().received() == ready.transport().received().push(padded)
            &&& pending.transport().sent() == ready.transport().sent()
            &&& 10 <= length <= final(output)@.len()
            &&& final(handler).calls() == old(handler).calls().push((admitted.skip(9), r.produced, r.completion))
            &&& old(handler).allowed(admitted.skip(9), r.produced, r.completion)
            &&& r.record == final(output)@.take(length as int)
            &&& witness.originated()
        }),
{
    let (pending, length) = ready.process(handler, wire, scratch, request, output)?;
    let ghost admitted = pending.opened_record();
    let ghost padded = pending.transport().received().last();
    let ghost event = handler.calls().last();
    proof {
        assert(admitted.skip(9) =~= admitted.subrange(9, admitted.len() as int));
        assert(padded.len() == 13 + ready.request_limit());
        assert(9 <= admitted.len() <= padded.len() - 4);
        assert(admitted == padded.subrange(4, 4 + admitted.len() as int));
        assert forall|i: int| 0 <= i < 8 implies
            #[trigger] admitted.subrange(1, 9)[i] == padded.subrange(5, 13)[i] by {
            assert(admitted[i + 1] == padded[i + 5]);
        }
        assert(admitted.subrange(1, 9) =~= padded.subrange(5, 13));
        assert(admitted.subrange(1, 9) == roster::stock::zero_id());
    }
    let record = &output[..length];
    let operand = app::prepare_response(record, Ghost(admitted), Ghost(event.1), Ghost(event.2));
    Some(Returned {
        pending, record_length: length, original_wire: Ghost(wire@), enrolled_owner: Ghost(owner),
        witness: Ghost(app::ResultRecord { produced: event.1, completion: event.2, record: record@, operand }),
    })
}

pub open spec fn admitted_seat<P: Primitives, G>(
    p: common::Source<P, G>, s: common::State<G>, address: usize, presented: Frame, request: Seq<u8>,
) -> bool {
    let state = s.app.src;
    let setup = dynamic::setup(p.src, state);
    let row = state.app.seats[address as int];
    let owner = setup.idx[address as int];
    let key = addressed::key(owner);
    let queue = state.app.app.queue;
    &&& owner.socket == address as nat
    &&& row.view.traffic.is_some()
    &&& presented.is_some() && presented == row.view.traffic.unwrap().0
    &&& row.request == Some(request)
    &&& !queue.0.0.used.contains(key) && !queue.0.0.awaiting_receipt.contains_key(key)
    &&& !queue.0.0.parked.contains_key(key) && !queue.1.contains_key(key)
}

pub fn qualified_pick(address: usize, word: u64) -> (choice: response::Actuation)
    ensures choice.model() == response::public_move(address, true),
{
    response::pick(address, word, None)
}

pub proof fn returning_cut<D: Hash, P: Primitives, G>(
    base: common::Program<u64, G>, route: response::Route, seed: u64, p: common::Source<P, G>,
    st: m::State<common::App<G>>, s: common::State<G>, turn: ordinary::Turn, channels: Seq<m::Channel>,
    address: usize, presented: Frame, returned: &Returned<P>, fuel: nat,
)
    requires
        response::routed(p, s, turn, address, presented),
        admitted_seat(p, s, address, presented, returned.request()),
        presented == Some(returned.original_wire()), returned.originated(),
        // The source must supply the record and stock operand of its actual
        // invocation, as witnessed by process_and_prepare. The receipt is
        // private and supplies no input to the installed response rule.
        ({
            let setup = dynamic::setup(p.src, s.app.src);
            &&& setup.idx[address as int] == returned.owner()
            &&& (setup.handler)(returned.owner(), returned.request().skip(9)) == Some(returned.result())
        }),
        response::registered(s.own, address),
        route(common::record(s, turn.signal).history, turn.signal, turn.act) == Some(address),
        st.local == s.app, fuel > 0,
        ordinary::choice(p, s.app) == Some((turn.input, turn.signal, raw_history::Choice::Original(turn.act))),
        ordinary::admissible(p, s.app, turn),
        dynamic::aligned(channels, m::State { local: s.app.src, phases: st.phases }),
        send::keyed(channels, st.phases),
        channels.len() == p.src.base.idx.len(), channels.len() == p.src.coins.len(),
        forall|j: int| 0 <= j < channels.len() ==> !(#[trigger] channels[j]).bit,
    ensures ({
        let a = response::with_response(base, route, response::threshold(None));
        let epochs = sender::retained_epochs(channels);
        let call = emission::response(address as nat);
        let next = common::step::<_, D, _, _>(a, seed, epochs, p, s);
        let driver = ordinary::driver::<D, _, _, _, _>(p);
        &&& response::prepared(p, s, address, presented)
        &&& returned.result().operand.operand(true).len() == 61454
        &&& next.own == s.own.push(response::public_move(address, true))
        &&& next.attempts == s.attempts.push((call, sender::emit(epochs, call)))
        &&& next.app == m::step(channels, driver, st, (driver.choose)(st.local).unwrap()).local
        &&& common::first::<_, D, _, _>(a, seed, channels, p, st, s, 1, 0).is_none()
    }),
{
    assert(app::response_ok(returned.request(), returned.result()));
    assert(response::prepared(p, s, address, presented));
    let rule = response::threshold(None);
    response::response_cut::<_, D, _, _>(base, route, rule, seed, p, st, s, turn, channels, address, presented, fuel, 0);
    common::attempt(sender::retained_epochs(channels), response::public_move(address, true), s.attempts);
    ordinary::reached::<D, _, _, _, _>(channels, p, st, turn);
    response::original_move(p, s, turn, address, presented);
    response::installed_move(base, route, rule, seed, common::record(s, turn.signal).history,
        turn.signal, turn.act, s.own, address);
    reveal_with_fuel(common::first, 2);
}

} // verus!
