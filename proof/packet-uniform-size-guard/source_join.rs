#[cfg(verus_keep_ghost)]
pub mod source_join {
use super::*;
use driver_guard as port;
use port::uniform::safe;
use port::prefixes::{Plan,React,Tape,walk};
use port::arguments::Value;
verus! {
pub open spec fn role(c:Input)->port::Input {
    match c {
        Input::Start=>port::Input::Start,Input::Context=>port::Input::Context,Input::Prologue=>port::Input::Prologue,
        Input::InitiatorFirst=>port::Input::InitiatorFirst,Input::InitiatorFinish=>port::Input::InitiatorFinish,
        Input::InitiatorSend=>port::Input::InitiatorSend,Input::InitiatorReceive=>port::Input::InitiatorReceive,
        Input::ResponderFlight=>port::Input::ResponderFlight,Input::ResponderReceive=>port::Input::ResponderReceive,
        Input::ResponderSend=>port::Input::ResponderSend,
    }
}
pub open spec fn label(c:Call)->port::Call {port::Call{channel:role(c.channel),context:c.context,session:c.session}}
pub open spec fn fields(input:In,n:u64)->Value {
    match input {
        In::Finish(f)=>Value::Peer(f.key,f.tag@),In::Request(b,k)|In::Response(b,k)=>Value::Send(b@,k,n),
        In::ReceiveRequest(b)|In::ReceiveResponse(b)=>Value::Receive(n,b@),
    }
}
pub open spec fn application(row:(Call,In,Out),ctr:u64)->port::Wire {
    let call=label(row.0);port::Wire{call,address:port::destination(call),body:fields(row.1,ctr)}
}
pub open spec fn flight<R>(row:(Call,FirstFlight,Option<R>))->port::Wire {
    let call=label(row.0);port::Wire{call,address:port::destination(call),body:Value::Peer(row.1.key,row.1.tag@)}
}
// Includes the exact raw bytes, use_original and addressed source slot.
// The v1 backend lacks a numeric counter field; the length result holds for every one.
pub open spec fn from_logs<R>(w:port::Wire,apps:blind_sizes::Log,flights:Seq<(Call,FirstFlight,Option<R>)>)->bool {
    match w.call.channel {
        port::Input::Start|port::Input::Context|port::Input::Prologue|port::Input::InitiatorFirst=>true,
        port::Input::ResponderFlight=>exists|i:int| 0<=i<flights.len() && w==flight(#[trigger] flights[i]),
        _=>exists|i:int,n:u64| 0<=i<apps.len() && w==#[trigger] application(apps[i],n),
    }
}
pub proof fn projected<R>(w:port::Wire,apps:blind_sizes::Log,flights:Seq<(Call,FirstFlight,Option<R>)>)
    requires blind_sizes::valid(apps),from_logs(w,apps,flights),
    ensures safe(w) {
    match w.call.channel {
        port::Input::Start|port::Input::Context|port::Input::Prologue|port::Input::InitiatorFirst=>{},
        port::Input::ResponderFlight=>{
            let i=choose|i:int| 0<=i<flights.len() && w==flight(#[trigger] flights[i]);
            assert(flights[i].1.tag@.len()==16);
        }
        _=>{
            let (i,n)=choose|i:int,n:u64| 0<=i<apps.len() && w==#[trigger] application(apps[i],n);
            let row=apps[i];assert(blind_sizes::row(row));match row.1 {
                In::Finish(f)=>blind_sizes::limits(row.0.channel,f.tag@.len()),
                In::Request(b,_)|In::Response(b,_)|In::ReceiveRequest(b)|In::ReceiveResponse(b)=>blind_sizes::limits(row.0.channel,b@.len()),
            }
        }
    }
}
pub proof fn unchanged<L,G,Q:TrafficOracle,P:PublicProjection,H:Digest>(machine:&Scheduler<Q,P,H>,
    plan:Plan<L>,react:React<L>,game:port::PacketOracle<G,u64>,l:L,s:port::Snapshot,g:G,t:Tape)
    where Q::Reply:SecondReply
    requires blind_sizes::valid(machine.applications()),
       ({ let raw=walk(plan,react,game,l,s,g,t,false);
          forall|i:int| 0<=i<raw.rows.len() ==> match (#[trigger] raw.rows[i]).wire {
              None=>true,Some(w)=>from_logs(w,machine.applications(),machine.received_flights())
          }
       }),
    ensures walk(plan,react,game,l,s,g,t,false)==walk(plan,react,game,l,s,g,t,true) {
    port::prefixes::first(plan,react,game,l,s,g,t);
    let raw=walk(plan,react,game,l,s,g,t,false);let kept=walk(plan,react,game,l,s,g,t,true);
    if kept.cut.is_some() {
        let k=kept.rows.len() as int;let w=kept.cut.unwrap();
        assert(raw.rows[k].wire==Some(w));
        projected(w,machine.applications(),machine.received_flights());
    }
}
}
}
