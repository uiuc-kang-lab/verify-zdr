//! Refine a nominated native response receive into the original raw read lane.
use crate::{demand, joint, machine, raw_driver as raw, raw_history, rows, wire_port::Read};
use vstd::prelude::*;

verus! {

pub open spec fn cap(k: Read) -> usize {
    if k.offset == 0 { 4 } else { 61470 }
}

pub open spec fn position(lane: raw::Lane) -> usize {
    (lane.ticket.offset + lane.have) as usize
}

pub open spec fn agreed(frame: Seq<u8>, lane: raw::Lane, seen: Seq<u8>, o: rows::Observation) -> bool {
    let k = lane.ticket;
    let stop = rows::Stopped { address: k.socket as nat, sample: o.sample, response: Some(o) };
    &&& k.phase == 4 && (k.offset == 0 || k.offset == 4) && k.budget == cap(k)
    &&& frame.len() == 61474 && frame.take(4) == seq![0u8, 0u8, 240u8, 30u8]
    &&& !lane.closed && lane.have < cap(k)
    &&& seen == frame.take(position(lane) as int)
    &&& o.request.call is RelayReceive && rows::reached(stop, o)
    &&& o.request.demand == cap(k) - lane.have
    &&& (o.returned matches Some(ret) ==>
        ret.bytes == frame.subrange(position(lane) as int, position(lane) + ret.bytes.len()))
}

pub open spec fn geometry(o: rows::Observation) -> Option<raw::Geometry> {
    match o.returned {
        None => None,
        Some(ret) if ret.bytes.len() == 0 => Some(raw::Geometry::Eof),
        Some(ret) => Some(raw::Geometry::Bytes(ret.bytes.len() as usize)),
    }
}

pub open spec fn lane_after(lane: raw::Lane, o: rows::Observation) -> raw::Lane {
    match geometry(o) {
        None => lane,
        Some(g) => match g {
            raw::Geometry::Eof => raw::Lane { closed: true, ..lane },
            raw::Geometry::Bytes(n) => raw::Lane { have: (lane.have + n) as usize, ..lane },
            _ => lane,
        },
    }
}

pub open spec fn physical(frame: Seq<u8>, lane: raw::Lane, o: rows::Observation)
    -> Option<raw_history::Physical>
{
    match geometry(o) {
        Some(g) => match raw::raw(lane.ticket, frame, position(lane), o.request.demand as usize, g) {
            Ok(row) => Some(row),
            Err(_) => None,
        },
        None => None,
    }
}

pub proof fn count_and_kind(frame: Seq<u8>, lane: raw::Lane, seen: Seq<u8>, o: rows::Observation)
    requires agreed(frame, lane, seen, o),
        o.returned matches Some(ret) ==> ret.bytes.len() > 0 ==> raw::vector(ret.bytes).is_some(),
    ensures ({
        let after = lane_after(lane, o);
        let row = physical(frame, lane, o);
        &&& after.ticket == lane.ticket
        &&& after.have <= cap(after.ticket)
        &&& match o.returned {
            None => row.is_none() && after == lane,
            Some(ret) if ret.bytes.len() == 0 => after.closed && after.have == lane.have
                && (row matches Some(p) && p.ticket == lane.ticket && p.cut == position(lane)
                    && p.demand == o.request.demand && p.returned is Eof),
            Some(ret) => !after.closed && after.have == lane.have + ret.bytes.len()
                && (row matches Some(p) && p.ticket == lane.ticket && p.cut == position(lane)
                    && p.demand == o.request.demand
                    && (p.returned matches demand::RawRow::Bytes(bytes) && bytes@ == ret.bytes)),
        }
    }),
{}

pub fn collect_exact(frame: &[u8], cut: usize, count: usize) -> (out: Vec<u8>)
    requires cut <= frame.len(), count <= frame.len() - cut,
    ensures out@ == frame@.subrange(cut as int, cut + count),
        raw::vector(out@).is_some(),
{
    raw::copy(frame, cut, count)
}

// This is the original raw driver's actual Receive transition. The caller
// supplies the reached model state, its independently published frame and the
// selected turn (including the environment's original signal).
pub proof fn original_receive<T, K, B, C, G>(
    setup: raw::Setup<T, K, B, C, G>, state: raw::State<T, B, K, C, G>,
    input: joint::Bytes, signal: joint::Bytes, frame: Seq<u8>, lane: raw::Lane,
    seen: Seq<u8>, o: rows::Observation,
)
    requires
        agreed(frame, lane, seen, o), o.returned.is_some(),
        o.returned.unwrap().bytes.len() > 0 ==> raw::vector(o.returned.unwrap().bytes).is_some(),
        !raw::stop(setup, state),
        raw_history::turn(raw::lift(setup.observer), state.history).0
            == Some((input, signal, raw_history::Choice::Receive(lane.ticket))),
        lane.ticket.socket < state.lanes.len(),
        state.lanes[lane.ticket.socket as int] == lane,
        state.bank.contains_key((lane.ticket.socket as nat, 4u8)),
        state.bank[(lane.ticket.socket as nat, 4u8)] == Some(frame),
        crate::wire_port::query((setup.base.memory)(state.core), crate::pending::query(lane.ticket))
            == Some(lane.ticket),
        (setup.geometry)(raw::public(joint::host_history(state.history)), lane.ticket, position(lane),
            o.request.demand as usize, state.tape[0].geometry) == geometry(o).unwrap(),
    ensures ({
        let next = raw::accept(setup, state, machine::Event::Local);
        &&& physical(frame, lane, o).is_some()
        &&& next.lanes == state.lanes.update(lane.ticket.socket as int, lane_after(lane, o))
        &&& next.history == state.history.push(raw_history::row(signal, physical(frame, lane, o).unwrap()))
        &&& next.bank == state.bank && next.core == state.core && next.actor == state.actor
        &&& next.tape == state.tape.skip(1) && next.problem == state.problem
    }),
{
    count_and_kind(frame, lane, seen, o);
    match geometry(o).unwrap() {
        raw::Geometry::Bytes(_) => {},
        raw::Geometry::Eof => {},
        _ => {},
    }
}

} // verus!
