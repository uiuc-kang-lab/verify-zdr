//! Relate the serial seat's actual response decision to the alternate packet source.
use crate::{common, dynamic, dynamic_emission as send, ideal_sender::Flow, ordinary,
    prompt_gate::Gate, response_choice as response, serial_controller as controller,
    serial_dispatch as dispatch};
use confined_boundary::noise_nk::Primitives;
use roster::duplex::Frame;
use vstd::prelude::*;

verus! {

pub open spec fn response_decision(
    slot: dispatch::Slot, prompts: Seq<Gate>, word: u64, limit: Option<u64>,
) -> dispatch::Decision<'static> {
    dispatch::decision(slot, controller::propose(prompts, word, limit,
        controller::Cut::Routed(controller::Route::Response(0))))
}

pub proof fn source_choice<P: Primitives, G>(
    source: common::Source<P,G>, state: common::State<G>, turn: ordinary::Turn, frame: Frame,
    slot: dispatch::Slot, prompts: Seq<Gate>, word: u64, limit: Option<u64>,
)
    requires dispatch::represents(slot,state.own), response::routed(source,state,turn,0,frame),
    ensures ({
        let decision = response_decision(slot,prompts,word,limit);
        let reference = send::expected(state.app.src,
            dynamic::task(source.src,state.app.src,turn.input,turn.signal,turn.act));
        let registered = response::registered(state.own,0);
        let enabled = response::below(word,limit);
        &&& !registered ==> decision == dispatch::Decision::Public
        &&& registered ==> decision == dispatch::Decision::Send { flow:Flow::Response, enabled }
        &&& (dispatch::move_of(decision) == Some(reference))
            == (registered && enabled == response::prepared(source,state,0,frame))
        &&& registered ==> response_decision(dispatch::update(slot,decision),prompts,word,limit)
            == dispatch::Decision::Public
    }),
{
    response::original_move(source,state,turn,0,frame);
    assert(response::registered(state.own,0) == (slot.honest && slot.request_spent && !slot.response_spent));
}

}
