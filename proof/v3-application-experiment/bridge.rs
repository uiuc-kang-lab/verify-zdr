// Executable witnesses for the protected inputs to the two game transitions.
use committed_application::{Sessions,Checkpoint,PrivatePort,Outcome};
use committed_application::application_length::{Address,Notice};
use confined_boundary::client;
use issued_outputs::RawPort;
use run_custody::ApplicationRoute;
use crate::experiment as e;
use vstd::prelude::*;

verus! {
pub open spec fn key(a:Address)->e::Address {
    e::Address{context:a.context,attempt:a.attempt,socket:a.socket}
}
// Both outcomes are private witnesses of completed application activations.
// Only their declared projections pass through the original game publisher.
pub enum Witness { Prepare(Option<e::Parked>), Submit(Outcome) }
pub open spec fn step(s:e::State<()>, a:e::Action, w:Witness)
    ->(e::State<()>,e::Visible<Outcome>,Seq<crate::joint::PrivateReply>)
{
    let prep:e::Prepare<(),(),Witness>=|_:(),_:(),_:e::Address,k:Witness|
        ((),match k {Witness::Prepare(p)=>p,_=>None});
    let send:e::Submit<(),(),Witness,Outcome>=|_:(),_:(),_:e::Address,_:nat,k:Witness| {
        let out=match k {Witness::Submit(o)=>o,_=>Outcome::Silent};
        ((),out,out==Outcome::Published)
    };
    let share:e::Share<()>=|_:e::Notice,_:()|false;
    let show:e::Publish<Outcome,(),Outcome>=|_:e::Address,_:nat,out:Outcome,_:()|out;
    e::world(prep,send,share,show)(s,(),a,(w,()))
}

pub fn prepare<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>(
    app:&mut Sessions<'p,C,G,R,H,P>,a:Address,Ghost(s):Ghost<e::State<()>>)->(r:Option<Notice>)
    requires old(app).valid(), !s.0.used.contains(key(a)),
    ensures r matches Some(n) ==> {
        let k=key(a);
        let p=e::Parked{owner:k,record:final(app).pending(a.socket).unwrap().bytes()};
        let next=step(s,e::Action::Prepare(k),Witness::Prepare(Some(p)));
        &&& n.owner==a && final(app).preparation(old(app),a.socket,true)
        &&& n.record_bytes==p.record.len() && next.0.1[k]==n.record_bytes
        &&& next.0.0.parked==s.0.parked.insert(k,p) && next.0.0.used==s.0.used.insert(k)
        &&& next.1.notice.is_none() && next.1.application.is_none() && next.2.len()==0
    },
    r.is_none() ==> *old(app)==*final(app)
        && step(s,e::Action::Prepare(key(a)),Witness::Prepare(None)).0==s,
{ app.prepare_v3(a) }

pub fn submit<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>(
    app:&mut Sessions<'p,C,G,R,H,P>,n:Notice,Ghost(s):Ghost<e::State<()>>)->(r:Option<Outcome>)
    requires old(app).valid(),e::coherent(s),s.0.parked.contains_key(key(n.owner)),
        old(app).v3_parked(n.owner)==Some(s.0.parked[key(n.owner)].record),
        old(app).released(n.owner)==Some(n.record_bytes as nat), s.1[key(n.owner)]==n.record_bytes,
    ensures r.is_some(), ({
        let k=key(n.owner);
        let o=r.unwrap();let next=step(s,e::Action::Submit(k),Witness::Submit(o));
        &&& next.0.1==s.1.remove(k) && next.0.0.parked==s.0.parked.remove(k)
        &&& final(app).prepared_return(old(app),n.owner.socket,o)
        &&& final(app).released(n.owner).is_none() && next.1.application==Some(o) && next.2.len()==0
        &&& next.0.0.awaiting_receipt==(if o==Outcome::Published {s.0.awaiting_receipt.insert(k,s.0.parked[k])}
            else{s.0.awaiting_receipt})
        &&& (o==Outcome::Published ==> {
            let sent=final(app).seats()[n.owner.socket as int].account()->Active_0.response().unwrap();
            &&& sent.produced().bytes()==next.0.0.awaiting_receipt[k].record
            &&& sent.ciphertext().len()==n.record_bytes+16
        })
    }),
{ proof { assert(s.0.parked[key(n.owner)].owner==key(n.owner)); } app.submit_v3(n) }
}
