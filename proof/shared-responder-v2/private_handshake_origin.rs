//! Relate the private registrar's genuine resident to the two flights on the authenticated socket.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use {
    application_scheduler::{
        SecondReply, application_lane::Digest, flight_sessions::{TrafficOracle,
        first_read_pool::flight_stream::flight_history::PublicProjection},
        private_ports::{Grant, ideal_port_events::{Event,Ledger}},
    },
    crate::{Checkpoint,PrivatePort,Sessions,borrowed_ideal_receipt::late_private_port::{old_origin,authenticated}},
    client_stream::Endpoint,
    confined_boundary::client,
    ideal_port_boundary::{
        composition::{Handler, Transport},
        handshake::Session,
        noise_nk::Primitives,
        source_transport_handoff::pool::{self, Command, Output, Pool, Resident},
    },
    issued_outputs::RawPort,
    query_driver::{Call, Input},
    run_custody::ApplicationRoute,
    wire_origin::{Answer, Payload},
};

verus! {

// Only the selected resident matters. Enrolling another row or spending another
// row leaves this resident unchanged. Taking this row closes it for good.
pub open spec fn follows<X:Primitives>(before:Resident<X>, after:Resident<X>)->bool {
    ||| before == after
    ||| after is Closed
    ||| exists|command:Command, out:Output| pool::applied(before, after, command, out)
}

pub proof fn from_pool_step<X:Primitives>(
    start:Seq<Resident<X>>, end:Seq<Resident<X>>, selected:usize, address:usize,
    command:Command, out:Output,
)
    requires selected < start.len(), pool::routed(start,end,address,command,out),
    ensures selected < end.len(), follows(start[selected as int],end[selected as int]),
{
    if address == selected {
        assert(pool::applied(start[selected as int],end[selected as int],command,out));
    }
}

pub open spec fn history<X:Primitives>(states:Seq<Seq<Resident<X>>>, address:usize)->bool {
    &&& forall|i:int| 0 <= i < states.len() ==> address < (#[trigger] states[i]).len()
    &&& forall|i:int| 0 <= i < states.len()-1 ==>
        #[trigger] follows(states[i][address as int], states[i+1][address as int])
}

/// Append a real pool change, including allocation of a different resident or
/// admission of another attempt. The predecessor contracts give equality of
/// this row on those operations, and closure on admission of this row.
pub proof fn extend_history<X:Primitives>(
    states:Seq<Seq<Resident<X>>>, next:Seq<Resident<X>>, address:usize,
)
    requires history(states,address), states.len()>0, address<next.len(),
        follows(states.last()[address as int],next[address as int]),
    ensures history(states.push(next),address),
{
    let more=states.push(next); let at=address as int;
    assert forall|i:int| 0<=i<more.len() implies address < (#[trigger] more[i]).len() by {
        if i<states.len() {assert(more[i]==states[i]);}
    }
    assert forall|i:int| 0<=i<more.len()-1 implies
        #[trigger] follows(more[i][at],more[i+1][at]) by {
        if i+1<states.len() {
            assert(follows(states[i][at],states[i+1][at]));
        }else{assert(more[i]==states.last() && more[i+1]==next);}
    }
}

proof fn scheduled_size<X:Primitives>(
    states:Seq<Seq<Resident<X>>>, commands:Seq<(usize,Command)>, returns:Seq<Output>, i:int,
)
    requires pool::scheduled(states,commands,returns), 0 <= i < states.len(),
    ensures states[i].len()==states.first().len(),
    decreases i,
{
    if i>0 {
        let j=i-1;
        assert(0<=j<commands.len());
        assert(pool::routed(states[j],states[j+1],commands[j].0,commands[j].1,returns[j]));
        scheduled_size(states,commands,returns,i-1);
    }
}

pub proof fn from_pool_schedule<X:Primitives>(
    states:Seq<Seq<Resident<X>>>, commands:Seq<(usize,Command)>, returns:Seq<Output>, selected:usize,
)
    requires pool::scheduled(states,commands,returns), selected < states.first().len(),
    ensures history(states,selected),
{
    assert forall|i:int| 0 <= i < states.len() implies selected < (#[trigger] states[i]).len() by {
        scheduled_size(states,commands,returns,i);
    }
    assert forall|i:int| 0 <= i < states.len()-1 implies
        #[trigger] follows(states[i][selected as int],states[i+1][selected as int]) by {
        let (address,command)=commands[i];
        assert(pool::routed(states[i],states[i+1],address,command,returns[i]));
        from_pool_step(states[i],states[i+1],selected,address,command,returns[i]);
    }
}

// The optional second flight is filled in at the resident's actual reply. The
// implication at an earlier cut makes no choice about a future response.
pub open spec fn carries<X:Primitives>(
    row:Resident<X>, session:Session, first:Seq<u8>, second:Option<Seq<u8>>,
)->bool {
    match row {
        Resident::First(o) => second.is_none() && o.initiator_session()==session && o.flight()==first,
        Resident::Second(a) => a.session()==session && a.first()==first
            && (second matches Some(packet) ==> a.flight()==packet),
        Resident::Application(p) => {
            let t=p.client().transcript();
            &&& p.session()==session && t.len()==2 && t[0]==first
            &&& second matches Some(packet) ==> t[1]==packet
        },
        Resident::Closed => true,
    }
}

proof fn transfer<X:Primitives>(before:Resident<X>,after:Resident<X>,
    session:Session,first:Seq<u8>,second:Option<Seq<u8>>)
    requires carries(before,session,first,second), follows(before,after),
    ensures carries(after,session,first,second),
{
    if before==after || after is Closed {return;}
    let (command,out)=choose|command:Command,out:Output| pool::applied(before,after,command,out);
    match (before,command) {
        (Resident::First(_),Command::Respond) => {},
        (Resident::Second(_),Command::Finish) => {},
        (Resident::Application(_),Command::Send(_)) => {},
        (Resident::Application(_),Command::Open(_)) => {},
        _ => {},
    }
}

pub proof fn through<X:Primitives>(states:Seq<Seq<Resident<X>>>,address:usize,start:int,end:int,
    session:Session,first:Seq<u8>,second:Option<Seq<u8>>)
    requires history(states,address), 0<=start<=end<states.len(),
        carries(states[start][address as int],session,first,second),
    ensures carries(states[end][address as int],session,first,second),
    decreases end-start,
{
    if start<end {
        through(states,address,start,end-1,session,first,second);
        let j=end-1;
        assert(0<=j<states.len()-1);
        assert(follows(states[j][address as int],states[j+1][address as int]));
        transfer(states[end-1][address as int],states[end][address as int],session,first,second);
    }
}

pub open spec fn emitted<X:Primitives>(row:Resident<X>,packet:Seq<u8>)->bool {
    match row {
        Resident::First(o) => packet==o.flight(),
        Resident::Second(a) => packet==a.flight(),
        _ => false,
    }
}

/// An honest socket has a unique attempt even if other sockets share its
/// request ID, finish out of allocation order, or use the same deployment.
pub proof fn distinct_recipients<'p,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,B:PrivatePort<H>>(
    app:Sessions<'p,C,N,R,H,B>, socket:usize, other:usize, ep:Endpoint, peer:Endpoint,
    grant:Grant, their_grant:Grant,
)
    requires app.valid(), socket!=other, authenticated(app,socket,ep), authenticated(app,other,peer),
        grant.address()==(ep.attempt,ep.context), their_grant.address()==(peer.attempt,peer.context),
    ensures ep.attempt!=peer.attempt, grant.address()!=their_grant.address(),
{
    let slots=app.hub().slots();
    if socket<other {
        assert(slots[socket as int].binding().attempt!=slots[other as int].binding().attempt);
    }else{
        assert(slots[other as int].binding().attempt!=slots[socket as int].binding().attempt);
    }
}

/// The inputs about the old handoff and the new endpoint are postconditions
/// of the addressed admit operation. Enrollment and the two earlier public
/// transfers supply the remaining relations between the independent executions.
pub proof fn socket_grant<'b,'p,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,B:PrivatePort<H>,
    G:TrafficOracle,P:PublicProjection,D:Digest,X:Primitives,A:Handler>(
    app:Sessions<'p,C,N,R,H,B>, socket:usize, ep:Endpoint,
    before:Ledger<'b,G,P,D,X,A>, after:Ledger<'b,G,P,D,X,A>, pool:Pool<X>, rest:Pool<X>, grant:Grant, wire:usize,
    states:Seq<Seq<Resident<X>>>, reply:int, seed:Seq<u8>, binding:[u8;32],
) where G::Reply:SecondReply,
    requires app.valid(), authenticated(app,socket,ep),
        old_origin(before,after,pool,rest,grant,ep.attempt,ep.context,ep.request as usize,wire),
        states.last()==pool.rows(), history(states,ep.attempt), 0<reply<states.len()-1,
        ({
            let s=app.hub().slots()[socket as int];
            let at=ep.attempt as int; let approved=app.hub().clients().approvals()[at].accepted;
            &&& approved.key@==X::public_model(seed) && approved.binding==binding
            &&& states.first()[at] matches Resident::First(o)
                && o.initiator_session().key@==X::public_model(seed) && o.initiator_session().binding==binding
            &&& emitted(states.first()[at],s.view().first@)
            &&& states[reply][at] is Second && emitted(states[reply][at],s.view().input)
        }),
    ensures ({
        let s=app.hub().slots()[socket as int]; let accepted=app.hub().clients().approvals()[ep.attempt as int].accepted;
        let first=s.binding().first_at.unwrap(); let finish=s.binding().finish_at.unwrap();
        let context=grant.address().1; let log=app.log();
        &&& grant.address()==(ep.attempt,ep.context) && wire==grant.seat()
        &&& s.binding().first_at.is_some() && s.binding().finish_at.is_some() && 0<=first<finish<log.len()
        &&& log[first]==(Call{channel:Input::InitiatorFirst,context,session:ep.attempt},Payload::First,Answer::First(s.view().first))
        &&& log[finish].0==Call{channel:Input::InitiatorFinish,context,session:ep.attempt}
        &&& log[finish].1 matches Payload::Finish(f) && f@==s.view().input
        &&& log[finish].2==Answer::Finished
        &&& after.log()==before.log().push(Event::Connect(grant,Session{key:accepted.key,binding:accepted.binding},
                                                seq![s.view().first@,s.view().input]))
    }),
{
    let s=app.hub().slots()[socket as int];
    let at=ep.attempt as int;
    let accepted=app.hub().clients().approvals()[at].accepted;
    let session=Session{key:accepted.key,binding:accepted.binding};
    let f=s.view().first@; let r=s.view().input;
    let origin=states.first()[at]->First_0;
    assert(origin.initiator_session().key =~= accepted.key);
    through(states,ep.attempt,0,reply,session,f,None);
    through(states,ep.attempt,reply,states.len()-1,session,f,Some(r));
    let p=states.last()[at]->Application_0;
    p.receiver_session();
    let t=p.client().transcript();
    assert(t =~= seq![f,r]);
}
}
