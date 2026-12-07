//! A reached header cut agrees with every published frame having the selected padded length.
use crate::{demand, joint, machine, raw_driver as raw, raw_history, rows, successor};
use vstd::prelude::*;

verus! {

pub open spec fn header() -> Seq<u8> { seq![0u8, 0u8, 240u8, 30u8] }

pub open spec fn at_header(lane: raw::Lane, seen: Seq<u8>, o: rows::Observation) -> bool {
    let k = lane.ticket;
    let stop = rows::Stopped {address: k.socket as nat, sample: o.sample, response: Some(o)};
    &&& k.phase == 4 && k.offset == 0 && k.budget == 4 && !lane.closed && lane.have < 4
    &&& seen == header().take(lane.have as int)
    &&& o.request.call is RelayReceive && rows::reached(stop,o)
    &&& o.request.demand == 4 - lane.have
    &&& (o.returned matches Some(ret) ==> ret.bytes == header().subrange(lane.have as int,
        lane.have + ret.bytes.len()))
}

pub proof fn header_agreement(frame: Seq<u8>, lane: raw::Lane, seen: Seq<u8>, o: rows::Observation)
    requires frame.len() == 61474, frame.take(4) == header(), at_header(lane,seen,o),
    ensures successor::agreed(frame,lane,seen,o),
{
    let cut = lane.have as int;
    assert(frame.take(cut) =~= header().take(cut));
    if let Some(ret) = o.returned {
        let end = cut + ret.bytes.len();
        assert(end <= 4);
        assert(frame.subrange(cut,end) =~= header().subrange(cut,end));
    }
}


pub proof fn original_header<T,K,B,C,G>(
    setup: raw::Setup<T,K,B,C,G>, state: raw::State<T,B,K,C,G>, input: joint::Bytes,
    signal: joint::Bytes, lane: raw::Lane, seen: Seq<u8>, o: rows::Observation,
)
    requires at_header(lane,seen,o), o.returned.is_some(),
        o.returned.unwrap().bytes.len() > 0 ==> raw::vector(o.returned.unwrap().bytes).is_some(),
        !raw::stop(setup,state),
        raw_history::turn(raw::lift(setup.observer),state.history).0
            == Some((input,signal,raw_history::Choice::Receive(lane.ticket))),
        lane.ticket.socket < state.lanes.len(), state.lanes[lane.ticket.socket as int] == lane,
        state.bank.contains_key((lane.ticket.socket as nat,4u8)),
        state.bank[(lane.ticket.socket as nat,4u8)] matches Some(f) && f.len() == 61474 && f.take(4) == header(),
        crate::wire_port::query((setup.base.memory)(state.core),crate::pending::query(lane.ticket)) == Some(lane.ticket),
        (setup.geometry)(raw::public(joint::host_history(state.history)),lane.ticket,successor::position(lane),
            o.request.demand as usize,state.tape[0].geometry) == successor::geometry(o).unwrap(),
    ensures ({
        let frame = state.bank[(lane.ticket.socket as nat,4u8)].unwrap();
        let next = raw::accept(setup,state,machine::Event::Local);
        let observed = successor::physical(frame,lane,o);
        &&& observed matches Some(row) && row.ticket == lane.ticket && row.cut == lane.have
            && row.demand == o.request.demand && match row.returned {
                demand::RawRow::Eof => o.returned.unwrap().bytes.len() == 0,
                demand::RawRow::Bytes(chunk) => chunk@ == o.returned.unwrap().bytes,
                _ => false,
            }
        &&& next.history == state.history.push(raw_history::row(signal,observed.unwrap()))
        &&& next.lanes == state.lanes.update(lane.ticket.socket as int,successor::lane_after(lane,o))
        &&& next.tape == state.tape.skip(1)
        &&& next.bank == state.bank && next.core == state.core && next.actor == state.actor
        &&& next.problem == state.problem
    }),
{
    let frame = state.bank[(lane.ticket.socket as nat,4u8)].unwrap();
    header_agreement(frame,lane,seen,o);
    successor::count_and_kind(frame,lane,seen,o);
    successor::original_receive(setup,state,input,signal,frame,lane,seen,o);
}
}
