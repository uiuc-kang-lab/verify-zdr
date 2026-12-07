//! Check the real registered socket and its public cursor on one scheduler operation.
use crate::{Sessions,Checkpoint,PrivatePort,external_flights::Phase as Actual};
use confined_boundary::{client,server,effects::measured_prelude::owned::Label};
use issued_outputs::{RawPort,public_second_writer::{self as public,Action,Observation,Phase,Cursor}};
use public_external::application_lane::Digest;
use run_custody::{ApplicationRoute,Profile,Destination,Peer};
use vstd::prelude::*;

verus! {
pub open spec fn phase(p:Actual)->Phase {
    match p {Actual::Header=>Phase::Header,Actual::Body=>Phase::Body,Actual::Flush=>Phase::Flush,
        Actual::Flushed=>Phase::Flushed,Actual::Failed=>Phase::Failed,Actual::Taken=>Phase::Taken}
}
pub open spec fn linked<'m,'w,C:client::Primitives,G:RawPort,S:server::Primitives,D:Digest,H:Checkpoint,P:PrivatePort<H>>(
    app:&Sessions<'_,C,G,Profile<'m,'w,S,D>,H,P>,cursor:&Cursor)->bool {
    &&& cursor.valid()
    &&& app.flights().at(cursor.address()) matches Some(f)
        && f.wire()==cursor.wire() && f.offset()==cursor.offset() && phase(f.phase())==cursor.phase()
}

pub fn step<'m,'w,C:client::Primitives,G:RawPort,S:server::Primitives,D:Digest,H:Checkpoint,P:PrivatePort<H>>(
    app:&mut Sessions<'_,C,G,Profile<'m,'w,S,D>,H,P>,cursor:&mut Cursor,action:Action,label:Label,
)->(out:(Observation,Option<Peer<'m,'w,D>>))
    requires old(app).valid(),linked(old(app),old(cursor)),
        (action==Action::Claim && old(cursor).phase()==Phase::Flushed) ==>
            old(app).flights().at(old(cursor).address()).unwrap().origin().epoch().is_some(),
    ensures final(app).valid(),linked(final(app),final(cursor)),final(app).log()==old(app).log(),final(app).seats()==old(app).seats(),
        final(cursor).address()==old(cursor).address(),final(cursor).wire()==old(cursor).wire(),
        final(cursor).phase()==public::next_phase(*old(cursor),action), final(cursor).offset()==public::next_offset(*old(cursor),action),
        out.0.view()==public::output(*old(cursor),action),
        out.1.is_some()==(action==Action::Claim && old(cursor).phase()==Phase::Flushed),
        out.1 matches Some(p) ==> ({
            let f=old(app).flights().at(old(cursor).address()).unwrap();let o=f.origin();
            &&& old(cursor).offset()==52 && final(cursor).phase()==Phase::Taken
            &&& Profile::<S,D>::linked(o.epoch().unwrap(),Destination::Registered(label),o.material(),p)
            &&& o.provenance() && run_custody::born::<Profile<S,D>>(o.epoch().unwrap(),old(cursor).address(),o.source().drop_last())
            &&& run_custody::released(o.source().last(),old(cursor).address(),o.first(),o.material())
        }),
        final(app).flights().at(old(cursor).address()).unwrap().origin()==old(app).flights().at(old(cursor).address()).unwrap().origin(),
        final(app).flights().ids()==old(app).flights().ids(),
        forall|i:int| 0<=i<old(app).flights().all().len() && old(app).flights().ids()[i]!=old(cursor).address()
            ==> #[trigger] final(app).flights().all()[i]==old(app).flights().all()[i],
{
    let ghost before=*cursor;
    let ghost f=old(app).flights().at(before.address()).unwrap();
    let ctx=cursor.context();
    let public_view=cursor.step(action);
    assert(f.limit()==public::limit(before));
    let actual=match action {
        Action::Bytes(n)=>(Observation::Bytes(app.second_bytes(ctx,n)),None),
        Action::Returned(ok)=>(Observation::Returned(app.second_return(ctx,ok)),None),
        Action::Claim=>{
            let worker=app.take_external(ctx,Destination::Registered(label));
            (Observation::Claim(worker.is_some()),worker)
        },
    };
    assert(actual.0.view()==public_view.view());
    actual
}
}
