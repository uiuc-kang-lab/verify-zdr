// Public scheduling of one already admitted dialogue.
use vstd::prelude::*;
use confined_boundary::composition::Transport;
use confined_boundary::{Completion, effects::{self, Hash, Io}, handshake::Endpoint, noise_nk::Primitives};
use crate::{actors, delayed::Parked, ideal_sender as sender, interleaved as app, joint, timed};

verus! {

pub enum Phase { Other, Response(usize) }

// Arm once on the enrolled response channel at admission. The public scheduler
// supplies the next addressed phase. No private result enters this decision.
pub fn activate<P:Primitives,I:Io>(ticket:&mut Option<sender::Enrolled<P>>, phase:Phase, io:&mut I)
    ->(attempt:Option<bool>)
    requires *old(ticket) matches Some(e) ==> e.direction()==sender::Flow::Response
        && e.transport().endpoint()==Endpoint::Server,
    ensures match (*old(ticket),phase) {
        (Some(e),Phase::Response(s)) if s==e.address() =>
            attempt.is_some() && final(ticket).is_none() &&
            effects::extension(old(io).observed(),final(io).observed(),
                effects::frame(P::seal_model(e.transport().send_key(),0,seq![],sender::operand(sender::Flow::Response)))),
        _ => attempt.is_none() && *final(ticket)==*old(ticket) && *final(io)==*old(io),
    },
{
    let Phase::Response(socket)=phase else {return None;};
    let Some(e)=ticket.as_ref() else {return None;};
    if socket!=e.socket_number(){return None;}
    let mut endpoint=ticket.take().unwrap();
    Some(endpoint.publish(socket,sender::Flow::Response,io))
}

// The packet is selected using the public socket alone. Only queue installation
// uses the real protected record (which already includes its encoded status).
pub open spec fn at_response<B,C>(epochs:Seq<Parked>,z:app::Setup<B,C>,u:app::State<B,C>,
    socket:nat, r:app::ResultRecord)->app::State<B,C> {
    let wire=sender::emit(epochs,sender::Call{socket,flow:sender::Flow::Response});
    app::sent_response(z,u,socket,wire,Some(r))
}

pub proof fn admitted_cut<D:Hash,B,C>(epochs:Seq<Parked>,z:app::Setup<B,C>,u:app::State<B,C>,
    input:joint::Bytes,signal:joint::Bytes,act:timed::Action<actors::Command>,socket:nat,r:app::ResultRecord)
    requires app::plan(z,u,input,act)==app::Plan::Response(socket,Some(r)),
    ensures at_response(epochs,z,u,socket,r)==sender::release::<D,B,C>(epochs,z,u,input,signal,act),
{}

// Admission fixes the authenticated frame and the fresh address. A returning
// handler supplies a canonical record for every completion, including rejection.
pub proof fn routed_cut<D:Hash,B,C>(epochs:Seq<Parked>,z:app::Setup<B,C>,u:app::State<B,C>,
    input:joint::Bytes,signal:joint::Bytes,act:timed::Action<actors::Command>,socket:nat,
    presented:roster::duplex::Frame,req:Seq<u8>,r:app::ResultRecord)
    requires !(act is Halt), !(act matches timed::Action::Ordinary(crate::schedule::Action::NextLaunch)),
        (z.route)(app::phases(u),joint::host_history(u.history),act)==app::Job::Response(socket,presented),
        socket<u.seats.len(), socket<z.idx.len(), z.idx[socket as int].socket==socket,
        u.seats[socket as int].phase is Response, u.seats[socket as int].view.traffic.is_some(),
        presented.is_some(), presented==u.seats[socket as int].view.traffic.unwrap().0,
        u.seats[socket as int].request==Some(req),
        ({
            let key=crate::addressed::key(z.idx[socket as int]);
            !u.app.queue.0.0.used.contains(key) && !u.app.queue.0.0.awaiting_receipt.contains_key(key)
            && !u.app.queue.0.0.parked.contains_key(key) && !u.app.queue.1.contains_key(key)
        }),
        (z.handler)(z.idx[socket as int],req.skip(9))==Some(r), app::response_ok(req,r),
    ensures at_response(epochs,z,u,socket,r)==sender::release::<D,B,C>(epochs,z,u,input,signal,act),
{
    admitted_cut::<D,B,C>(epochs,z,u,input,signal,act,socket,r);
}

// Relate canonical real status bytes to the equal-width private packet-game
// operand. The simulator's addressed command is identical for any two outcomes.
pub proof fn outcomes(socket:nat,req:Seq<u8>,left:app::ResultRecord,right:app::ResultRecord)
    requires app::response_ok(req,left), app::response_ok(req,right),
    ensures
        sender::call(app::Plan::Response(socket,Some(left)))==Some(sender::Call{socket,flow:sender::Flow::Response}),
        sender::call(app::Plan::Response(socket,Some(right)))==sender::call(app::Plan::Response(socket,Some(left))),
        left.operand.operand(true).len()==61454, right.operand.operand(true).len()==61454,
        left.operand.operand(true)[13]==left.record[9],
        match left.completion {
            Completion::Complete(n) if n<=left.produced.len() => left.record[9]==0,
            Completion::Rejected => left.record[9]==1,
            Completion::Cancelled => left.record[9]==2,
            _ => left.record[9]==3,
        },
{
    assert(left.operand.operand(true).subrange(4,4+left.record.len() as int)[9]==left.operand.operand(true)[13]);
}
}
