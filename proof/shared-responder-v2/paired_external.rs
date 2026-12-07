//! Execute one common scheduler action on the two distinct application dispatchers.
use crate as predicted;
use crate::external_flights::{Flight, Phase};
use owned_application as fixed;
use fixed::external_flights::{Flight as FixedFlight, Phase as FixedPhase};
use confined_boundary::client;
use issued_outputs::RawPort;
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {
pub enum Action { Write(usize), Return(bool) }
pub enum Observation { Bytes(Vec<u8>), Returned(bool) }

pub open spec fn agrees(a:Observation,b:Observation)->bool {
    match (a,b) {
        (Observation::Bytes(x),Observation::Bytes(y)) => x@==y@,
        (Observation::Returned(x),Observation::Returned(y)) => x==y,
        _ => false,
    }
}

/// Return the first differing byte within a write observed on both sockets.
pub fn first_byte(left:&[u8], right:&[u8])->(out:Option<usize>)
    requires left.len()==right.len(),
    ensures out.is_none()==(left@==right@),
        out matches Some(i) ==> i<left.len() && left[i as int]!=right[i as int]
            && left@.take(i as int)==right@.take(i as int),
{
    let mut i=0;
    while i<left.len()
        invariant i<=left.len(),left.len()==right.len(),
            forall|j:int| 0<=j<i ==> #[trigger] left[j]==right[j],
        decreases left.len()-i,
    {
        if left[i]!=right[i] {
            assert(left@.take(i as int) =~= right@.take(i as int));
            return Some(i);
        }
        i+=1;
    }
    assert(left@ =~= right@);
    None
}

pub open spec fn phase_matches(l: FixedPhase, r: Phase) -> bool {
    match l {
        FixedPhase::Header => r == Phase::Header,
        FixedPhase::Body => r == Phase::Body,
        FixedPhase::Flush => r == Phase::Flush,
        FixedPhase::Flushed => r == Phase::Flushed,
        FixedPhase::Failed => r == Phase::Failed,
        FixedPhase::Taken => r == Phase::Taken,
    }
}

pub open spec fn aligned<R: ApplicationRoute>(l: Option<FixedFlight<R>>, r: Option<Flight<R>>) -> bool {
    l.is_some() && r.is_some() && l.unwrap().offset() == r.unwrap().offset()
        && phase_matches(l.unwrap().phase(), r.unwrap().phase())
}

// The two applications can have different handlers, private ports and raw game
// states. The relation tests only this context's public write state.
pub fn step<C:client::Primitives, G:RawPort, K:RawPort, R:ApplicationRoute,
            H:fixed::Checkpoint, P:fixed::PrivatePort<H>, J:predicted::Checkpoint, Q:predicted::PrivatePort<J>>(
    left: &mut fixed::Sessions<'_, C,G,R,H,P>, right: &mut predicted::Sessions<'_, C,K,R,J,Q>,
    ctx:usize, action:Action,
) -> (views:(Observation,Observation))
    requires old(left).valid(), old(right).valid(),
        aligned(old(left).flights().at(ctx),old(right).flights().at(ctx)),
    ensures final(left).valid(),final(right).valid(),
        aligned(final(left).flights().at(ctx),final(right).flights().at(ctx)),
        final(left).seats()==old(left).seats(),final(right).seats()==old(right).seats(),
        final(left).log()==old(left).log(),final(right).log()==old(right).log(),
        final(left).flights().ids()==old(left).flights().ids(),final(right).flights().ids()==old(right).flights().ids(),
        forall|i:int| 0<=i<old(left).flights().all().len() && old(left).flights().ids()[i]!=ctx
            ==> #[trigger] final(left).flights().all()[i]==old(left).flights().all()[i],
        forall|i:int| 0<=i<old(right).flights().all().len() && old(right).flights().ids()[i]!=ctx
            ==> #[trigger] final(right).flights().all()[i]==old(right).flights().all()[i],
        ({
            let l=old(left).flights().at(ctx).unwrap(); let r=old(right).flights().at(ctx).unwrap();
            let end=final(left).flights().at(ctx).unwrap().offset() as int;
            let start=l.offset() as int;
            &&& final(left).flights().at(ctx).unwrap().origin()==l.origin()
            &&& final(right).flights().at(ctx).unwrap().origin()==r.origin()
            &&& match action {
                Action::Write(n) => {
                    &&& views.0 is Bytes && views.1 is Bytes
                    &&& end==start+if n<=l.limit()-start {n as int}else{0int}
                    &&& views.0->Bytes_0@==l.wire().subrange(start,end)
                    &&& views.1->Bytes_0@==r.wire().subrange(start,end)
                    &&& agrees(views.0,views.1)==(l.wire().subrange(start,end)==r.wire().subrange(start,end))
                },
                Action::Return(ok) => views.0 is Returned && views.1 is Returned && agrees(views.0,views.1) && end==start
                    && views.0->Returned_0==(matches!(l.phase(),FixedPhase::Header|FixedPhase::Body|FixedPhase::Flush)
                         && (!ok || start==l.limit())),
            }
        }),
{
    let ghost l=left.flights().at(ctx).unwrap();
    let ghost r=right.flights().at(ctx).unwrap();
    assert(l.limit()==r.limit());
    match action {
        Action::Write(n) => {
            let a=left.second_bytes(ctx,n);
            let b=right.second_bytes(ctx,n);
            (Observation::Bytes(a),Observation::Bytes(b))
        },
        Action::Return(ok) => {
            let a=left.second_return(ctx,ok);
            let b=right.second_return(ctx,ok);
            (Observation::Returned(a),Observation::Returned(b))
        },
    }
}

pub open spec fn eligible<R:ApplicationRoute>(w:run_custody::Writing<R>, choice:R::Selection)->bool {
    w.epoch().is_some() && R::allowed(w.epoch().unwrap(),choice)
}

/// A protected handoff for the reached context. Neither experiment receives
/// the other experiment's destination, epoch, key material or peer.
pub fn handoff<C:client::Primitives, G:RawPort, K:RawPort, R:ApplicationRoute,
               H:fixed::Checkpoint, P:fixed::PrivatePort<H>, J:predicted::Checkpoint, Q:predicted::PrivatePort<J>>(
    left: &mut fixed::Sessions<'_, C,G,R,H,P>, right: &mut predicted::Sessions<'_, C,K,R,J,Q>,
    ctx:usize, lc:R::Selection, rc:R::Selection,
) -> (peers:(Option<R::Peer>,Option<R::Peer>))
    requires old(left).valid(),old(right).valid(),
        aligned(old(left).flights().at(ctx),old(right).flights().at(ctx)),
    ensures final(left).valid(),final(right).valid(),
        final(left).hub()==old(left).hub(),final(right).hub()==old(right).hub(),
        final(left).seats()==old(left).seats(),final(right).seats()==old(right).seats(),
        ({
            let l=old(left).flights().at(ctx).unwrap(); let r=old(right).flights().at(ctx).unwrap();
            &&& (peers.0.is_some()!=peers.1.is_some())==
                (l.phase()==FixedPhase::Flushed && eligible(l.origin(),lc)!=eligible(r.origin(),rc))
            &&& (l.phase()!=FixedPhase::Flushed ==> peers.0.is_none() && peers.1.is_none())
            &&& (l.phase()==FixedPhase::Flushed ==> final(left).flights().at(ctx).unwrap().phase()==FixedPhase::Taken
                && final(right).flights().at(ctx).unwrap().phase()==Phase::Taken)
            &&& (peers.0 matches Some(p) ==> R::linked(l.origin().epoch().unwrap(),lc,l.origin().material(),p))
            &&& (peers.1 matches Some(p) ==> R::linked(r.origin().epoch().unwrap(),rc,r.origin().material(),p))
        }),
{
    let lp=left.take_external(ctx,lc);
    let rp=right.take_external(ctx,rc);
    (lp,rp)
}
}
