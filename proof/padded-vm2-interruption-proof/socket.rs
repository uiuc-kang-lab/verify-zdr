//! The original post-publication response reader and its independent confirmation.
use super::{Confirmation, Run, Stage};
use super::super::Route;
use crate::{addressed,experiment,registry::Exchange,vm2_workers};
use alloc::vec::Vec;
use confined_boundary::{effects::{self,Hash,Io},noise_nk::Primitives};
use vstd::prelude::*;

verus! {
pub open spec fn record<I:Io,J:Io>(run:Run<I,J>)->Option<Seq<u8>> {
    match run.private() { Some(m)=>Some(m@), None=>None }
}

pub open spec fn read_bytes<I:Io,J:Io>(route:Route<I,J>,run:Run<I,J>)->Seq<u8> {
    run.sockets().0.received().skip(route.sockets().0.received().len() as int)
}

pub fn receive<I:Io,J:Io,P:Primitives,D:Hash>(
    mut r:Route<I,J>, x:&mut Exchange<P>, wire:[u8;61474], mut tx:Vec<u8>,
    mut response:Vec<u8>, writer:&mut Ghost<bool>,
)->(out:Run<I,J>)
    requires old(x).valid(),
    ensures final(x).valid(),
        final(x).state()==addressed::poll(old(x).state(),r.owner(),record(out).is_some()).0,
        out.owner()==r.owner(),out.frame()==wire@,
        out.sockets().1==r.sockets().1,
        out.sockets().0.received()==r.sockets().0.received()+read_bytes(r,out),
        read_bytes(r,out).len()<=61474,
        read_bytes(r,out).len()<61474 ==> out.at()==Stage::ResponseReadStopped
            && record(out).is_none() && !final(writer)@ && *final(x)==*old(x)
            && out.sockets().0.observed()==r.sockets().0.observed(),
        final(writer)@ == record(out).is_some(),
        final(writer)@ ==> read_bytes(r,out)==wire@ && out.at()==Stage::Released && record(out).is_some(),
        record(out).is_some() ==> read_bytes(r,out)==wire@
            && record(out)==Some(old(x).state().0.awaiting_receipt[addressed::key(r.owner())].record)
            && out.sockets().0.observed()==r.sockets().0.observed()+effects::frame(D::digest(wire@.skip(4))@),
{
    let a=r.address();
    proof {*writer=Ghost(false);}
    // ORIGINAL_RESPONSE_READER
}

// The independently enrolled pools may both allocate local socket index zero.
// The common protected queue binds each parked record to its full owner.
pub fn run_pair<I:Io,J:Io,P:Primitives,D:Hash>(
    victim:Route<I,J>, survivor:Route<I,J>, vx:&mut Exchange<P>, sx:&mut Exchange<P>,
    vf:[u8;61474], sf:[u8;61474], Ghost(state):Ghost<experiment::State<()>>, writer:&mut Ghost<bool>
)->(runs:(Run<I,J>,Run<I,J>))
    requires old(vx).valid(),old(sx).valid(),
        addressed::key(victim.owner())!=addressed::key(survivor.owner()),
        old(vx).pending(victim.owner()), old(sx).pending(survivor.owner()),
        state.0.awaiting_receipt.contains_key(addressed::key(victim.owner())),
        state.0.awaiting_receipt.contains_key(addressed::key(survivor.owner())),
        state.0.awaiting_receipt[addressed::key(victim.owner())]
            ==old(vx).state().0.awaiting_receipt[addressed::key(victim.owner())],
        state.0.awaiting_receipt[addressed::key(survivor.owner())]
            ==old(sx).state().0.awaiting_receipt[addressed::key(survivor.owner())],
        vf@.is_suffix_of(victim.sockets().1.observed()),
        sf@.is_suffix_of(survivor.sockets().1.observed()),
    ensures runs.0.owner()==victim.owner(),runs.1.owner()==survivor.owner(),
        runs.0.frame()==vf@,runs.1.frame()==sf@,
        read_bytes(victim,runs.0).len()<61474 ==> runs.0.at()==Stage::ResponseReadStopped && record(runs.0).is_none()
            && vm2_workers::client_poll(state,victim.owner(),record(runs.0))==(state,(),seq![])
            && *final(vx)==*old(vx)
            && runs.0.sockets().0.observed()==victim.sockets().0.observed(),
        ({
            let v=read_bytes(victim,runs.0);
            &&& v.len()<61474 && v==vf@.take(v.len() as int)
                && read_bytes(survivor,runs.1)==sf@ && final(writer)@ ==> {
                &&& vm2_workers::outcomes(victim.owner(),survivor.owner(),state,record(runs.0),record(runs.1))
                &&& runs.1.at()==Stage::Released
                &&& record(runs.1)==Some(state.0.awaiting_receipt[addressed::key(survivor.owner())].record)
                &&& final(sx).state()==addressed::poll(old(sx).state(),survivor.owner(),true).0
                &&& !final(sx).state().0.awaiting_receipt.contains_key(addressed::key(survivor.owner()))
                &&& runs.1.sockets().0.observed()==survivor.sockets().0.observed()+effects::frame(D::digest(sf@.skip(4))@)
                &&& runs.1.sockets().1==survivor.sockets().1
            }
        }),
{
    let mut stopped=Ghost(false);
    let short=receive::<I,J,P,D>(victim,vx,vf,alloc::vec![0u8;61454],alloc::vec![0u8;61450],&mut stopped);
    let full=receive::<I,J,P,D>(survivor,sx,sf,alloc::vec![0u8;61454],alloc::vec![0u8;61450],writer);
    proof {
        if read_bytes(victim,short).len()<61474 {
            vm2_workers::refusal(state,victim.owner(),record(short));
        }
        if read_bytes(victim,short).len()<61474 && writer@ {
            vm2_workers::finish(victim.owner(),survivor.owner(),state,record(short),record(full));
        }
    }
    (short,full)
}

pub fn split_survivor<I:Io,J:Io>(run:Run<I,J>)->(parts:(Stage,Option<Vec<u8>>,Confirmation<I,J>))
    requires run.at()==Stage::Released,
    ensures parts.0==Stage::Released && parts.1==run.private(),parts.2.eligible(),
        parts.2.frame()==run.frame() && parts.2.sockets()==run.sockets(),
{ run.split() }

// The caller retains ownership of the confirmation capability after splitting
// the survivor's Run. Only this later action can consume a service receipt.
pub fn confirm_survivor<I:Io,J:Io,D:Hash>(c:Confirmation<I,J>)->(out:(bool,J))
    requires c.frame().len()==61474,
    ensures out.1.observed()==c.sockets().1.observed(),
        out.0 ==> out.1.received()==c.sockets().1.received()+effects::frame(D::digest(c.frame().skip(4))@),
{ c.confirm::<D>() }
}
