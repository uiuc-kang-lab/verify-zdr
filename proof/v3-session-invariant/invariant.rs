//! Synchronization over the whole application seat array and V3 maps.
use committed_application::{Sessions,Checkpoint,PrivatePort,Outcome};
use committed_application::application_length::{Address,Notice};
use confined_boundary::client;
use issued_outputs::RawPort;
use run_custody::ApplicationRoute;
use crate::{experiment as e,bridge::{key,step,Witness}};
use vstd::prelude::*;

verus! {
pub open spec fn owner(k:e::Address)->Address {
    Address{context:k.context,attempt:k.attempt,socket:k.socket}
}
pub open spec fn held(s:e::State<()>,k:e::Address)->Option<Seq<u8>> {
    if s.0.parked.contains_key(k) {Some(s.0.parked[k].record)} else {None}
}
pub open spec fn synced<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>(
    app:&Sessions<'p,C,G,R,H,P>,s:e::State<()>)->bool {
    &&& app.valid() && e::coherent(s)
    &&& forall|k:e::Address| #[trigger] app.v3_parked(owner(k))==held(s,k)
    &&& forall|k:e::Address| #[trigger] s.0.used.contains(k) ==> !(app.scoped(owner(k)) && app.response_due(k.socket))
}
pub proof fn start<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>(
    app:&Sessions<'p,C,G,R,H,P>)
    requires app.valid(), forall|a:Address| #[trigger] app.v3_parked(a).is_none(),
    ensures synced(app,e::fresh(())),
{
    e::empty_start(());
    assert forall|k:e::Address| #[trigger] app.v3_parked(owner(k))==held(e::fresh(()),k) by {
        assert(app.v3_parked(owner(k)).is_none());
    }
}

proof fn frame<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>(
    old:&Sessions<'p,C,G,R,H,P>,new:&Sessions<'p,C,G,R,H,P>,a:Address,k:e::Address)
    requires k!=key(a),old.scoped(a),new.scoped(a),
        new.seats().len()==old.seats().len(), forall|i:int| 0<=i<old.seats().len() && i!=a.socket ==> #[trigger] new.seats()[i]==old.seats()[i],
    ensures new.v3_parked(owner(k))==old.v3_parked(owner(k)),
        (new.scoped(owner(k)) && new.response_due(k.socket))==(old.scoped(owner(k)) && old.response_due(k.socket)),
{
    if k.socket==a.socket {
        assert(!old.scoped(owner(k)) && !new.scoped(owner(k)));
    } else if k.socket<old.seats().len() {assert(new.seats()[k.socket as int]==old.seats()[k.socket as int]);}
}

pub fn prepare<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>(
    app:&mut Sessions<'p,C,G,R,H,P>,a:Address,Ghost(s):Ghost<e::State<()>>)
    ->(r:(Option<Notice>,Ghost<e::State<()>>))
    requires synced(old(app),s),
    ensures synced(final(app),r.1@),
        r.0.is_some()==(old(app).scoped(a) && old(app).response_due(a.socket)),
        r.0.is_none() ==> r.1@==s && *final(app)==*old(app),
        ({
            let k=key(a);let w=Witness::Prepare(if r.0.is_some() {
                Some(e::Parked{owner:k,record:final(app).v3_parked(a).unwrap()})} else{None});
            let next=step(s,e::Action::Prepare(k),w);
            &&& r.1@==next.0 && next.1.notice.is_none() && next.1.application.is_none() && next.2.len()==0
            &&& (r.0 matches Some(n) ==> n.owner==a && r.1@.1[k]==n.record_bytes)
        }),
{
    let event=app.prepare_v3(a);
    let ghost k=key(a);
    let ghost w=Witness::Prepare(if event.is_some() {Some(e::Parked{owner:k,record:app.v3_parked(a).unwrap()})}else{None});
    let ghost next=step(s,e::Action::Prepare(k),w).0;
    proof {
        if event.is_some() {
            assert(!s.0.used.contains(k));
            assert forall|j:e::Address| #[trigger] app.v3_parked(owner(j))==held(next,j) by {
                if j!=k {frame(old(app),app,a,j);}
            }
            assert forall|j:e::Address| #[trigger] next.0.used.contains(j) implies !(app.scoped(owner(j)) && app.response_due(j.socket)) by {
                if j!=k {frame(old(app),app,a,j);}
            }
            assert forall|j:e::Address| next.0.parked.contains_key(j) implies ({
                let p=#[trigger] next.0.parked[j];p.owner==j && next.1[j]==p.record.len()
            }) by {if j!=k {assert(s.0.parked.contains_key(j));}}
        }
    }
    (event,Ghost(next))
}

pub fn submit<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>(
    app:&mut Sessions<'p,C,G,R,H,P>,n:Notice,Ghost(s):Ghost<e::State<()>>)
    ->(r:(Option<Outcome>,Ghost<e::State<()>>))
    requires synced(old(app),s),
    ensures synced(final(app),r.1@),
        r.0.is_some()==(s.1.contains_key(key(n.owner)) && s.1[key(n.owner)]==n.record_bytes),
        r.0.is_none() ==> *final(app)==*old(app) && r.1@==s,
        r.0 matches Some(out) ==> {
            let k=key(n.owner);let next=step(s,e::Action::Submit(k),Witness::Submit(out));
            &&& r.1@==next.0 && next.1.application==Some(out) && next.2.len()==0
            &&& next.0.0.awaiting_receipt==(if out==Outcome::Published{s.0.awaiting_receipt.insert(k,s.0.parked[k])}else{s.0.awaiting_receipt})
            &&& (out==Outcome::Published ==> final(app).seats()[n.owner.socket as int].account()->Active_0.response().unwrap().produced().bytes()==next.0.0.awaiting_receipt[k].record)
        },
{
    let ghost k=key(n.owner);
    proof {
        assert(old(app).v3_parked(owner(k))==held(s,k));
        if s.0.parked.contains_key(k) {assert(s.0.parked[k].owner==k && s.1[k]==s.0.parked[k].record.len());}
    }
    let event=app.submit_v3(n);
    let Some(out)=event else{return (event,Ghost(s));};
    let ghost next=step(s,e::Action::Submit(k),Witness::Submit(out)).0;
    proof {
        assert(old(app).pending(n.owner.socket).is_some());
        assert(app.scoped(n.owner));
        assert forall|j:e::Address| #[trigger] app.v3_parked(owner(j))==held(next,j) by {
            if j!=k {frame(old(app),app,n.owner,j);}
        }
        assert forall|j:e::Address| #[trigger] next.0.used.contains(j) implies !(app.scoped(owner(j)) && app.response_due(j.socket)) by {
            if j!=k {frame(old(app),app,n.owner,j);}
        }
        assert forall|j:e::Address| next.0.awaiting_receipt.contains_key(j) implies (#[trigger] next.0.awaiting_receipt[j]).owner==j by {
            if j!=k || out!=Outcome::Published {assert(s.0.awaiting_receipt.contains_key(j));}
        }
    }
    (event,Ghost(next))
}

/// Eligible seats may also be admitted in a populated initial application via start.
pub fn new<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>(
    game:G,route:R,handler:H,epochs:usize,attempts:usize,prediction:committed_application::socket_prediction::Prediction)
    ->(app:Sessions<'p,C,G,R,H,P>)
    requires game.sent().len()==0,route.configured(),handler.ready(),
    ensures synced(&app,e::fresh(())),
{
    let app=Sessions::new(game,route,handler,epochs,attempts,prediction);
    proof {
        assert forall|a:Address| #[trigger] app.v3_parked(a).is_none() by {}
        start(&app);
    }
    app
}

/// I/O and other steps whose application seat array stays fixed can leave
/// the game maps untouched. Handler and public I/O history may change.
pub proof fn same_seats<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>(
    before:&Sessions<'p,C,G,R,H,P>,after:&Sessions<'p,C,G,R,H,P>,s:e::State<()>)
    requires synced(before,s),after.valid(),after.seats()==before.seats(),
    ensures synced(after,s),
{
    assert forall|j:e::Address| #[trigger] after.v3_parked(owner(j))==held(s,j) by {
        assert(before.v3_parked(owner(j))==held(s,j));
    }
}
pub enum Activation {Prepare(Address), Submit(Notice)}

/// Arbitrarily truncated schedules are allowed; a caller may also choose
/// the next activation interactively by invoking the individual wrappers.
pub fn prefix<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>(
    app:&mut Sessions<'p,C,G,R,H,P>,script:&[Activation],limit:usize,Ghost(initial):Ghost<e::State<()>>)
    ->(s:Ghost<e::State<()>>)
    requires synced(old(app),initial),limit<=script.len(),
    ensures synced(final(app),s@),limit==0 ==> s@==initial && *final(app)==*old(app),
{
    let mut state=Ghost(initial);
    let mut i=0;
    while i<limit
        invariant i<=limit<=script.len(),synced(app,state@),
            i==0 ==> state@==initial && *app==*old(app),
        decreases limit-i,
    {
        match &script[i] {
            Activation::Prepare(a)=>{state=prepare(app,*a,state).1;}
            Activation::Submit(n)=>{state=submit(app,*n,state).1;}
        }
        i+=1;
    }
    state
}
}
