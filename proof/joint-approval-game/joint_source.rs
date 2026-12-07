use alloc::vec::Vec;
use vstd::prelude::*;
use crate::{binding_game as game, binding_monitor::{Archive, Query}, fork_origin, fork_source::{self, Seen},
    nitro_client::{Attested, Authority, Initiator}, policy, probe::Port, receipt_gate::Epoch};

verus! {

// The only generator inputs are the pre-draw public state, this challenge and
// this continuation's tape. None represents an offer that never reaches the test.
pub trait Generator {
    fn offer(&self, prior: &[u8], nonce: &[u8; 32], tape: &[u8]) -> Option<Vec<u8>>;
}

pub fn draw<G:Generator,A:Authority,N:Initiator>(generator:&G, prior:&[u8], nonce:&[u8;32],
    tape:&[u8], verifier:&mut Attested<A,N>, expected:policy::Policy,
    Ghost(epochs):Ghost<Seq<Epoch>>, Ghost(archive):Ghost<Archive>) -> (s:Option<Seen>)
    ensures s.is_some() ==> s.unwrap().sound::<A,N>() && s.unwrap().nonce==*nonce,
{
    match generator.offer(prior,nonce,tape) {
        None=>None,
        Some(wire)=>Some(fork_source::observe(verifier,expected,nonce,&wire,Ghost(epochs),Ghost(archive))),
    }
}

pub open spec fn approved(x:Option<Seen>)->bool {
    x.is_some() && x.unwrap().report.is_some()
}

pub open spec fn verified(prior:Seq<game::Call>,x:Option<Seen>)->Seq<game::Call> {
    if approved(x) {prior.push(game::Call::Submit(Query::Verify(x.unwrap().report.unwrap().raw())))} else {prior}
}

pub open spec fn compare(x:Option<Seen>,y:Option<Seen>)->bool {
    x.is_some() && y.is_some() && fork_source::reusable(x.unwrap(),y.unwrap())
}

pub open spec fn log(prior:Seq<game::Call>,x:Option<Seen>,y:Option<Seen>)->Seq<game::Call> {
    let checks=verified(verified(prior,x),y);
    if compare(x,y) {checks.push(game::Call::Submit(Query::Compare(
        x.unwrap().report.unwrap().preimage@, y.unwrap().report.unwrap().preimage@)))} else {checks}
}

pub fn emit<A:Authority,N:Initiator,P:Port>(port:&mut P,x:&Option<Seen>,y:&Option<Seen>)
    requires x.is_some() ==> x.unwrap().sound::<A,N>(), y.is_some() ==> y.unwrap().sound::<A,N>(),
    ensures final(port).calls()==log(old(port).calls(),*x,*y),
{
    if let Some(a)=x { fork_origin::verify(port,a); }
    if let Some(b)=y { fork_origin::verify(port,b); }
    if let (Some(a),Some(b))=(x,y) { fork_source::compare::<A,N,P>(port,a,b); }
}

pub fn run<G:Generator,A:Authority,N:Initiator,P:Port>(generator:&G,prior:&[u8],port:&mut P,
    left:&mut Attested<A,N>, right:&mut Attested<A,N>, expected:policy::Policy,
    a:&[u8;32],b:&[u8;32],left_tape:&[u8],right_tape:&[u8],
    Ghost(epochs):Ghost<Seq<Epoch>>,Ghost(archive):Ghost<Archive>) -> (pair:(Option<Seen>,Option<Seen>))
    ensures final(port).calls()==log(old(port).calls(),pair.0,pair.1),
        pair.0.is_some() ==> pair.0.unwrap().sound::<A,N>() && pair.0.unwrap().nonce==*a,
        pair.1.is_some() ==> pair.1.unwrap().sound::<A,N>() && pair.1.unwrap().nonce==*b,
{
    let x=draw(generator,prior,a,left_tape,left,policy::Policy{platform:expected.platform,measurement:expected.measurement,deployment:expected.deployment},Ghost(epochs),Ghost(archive));
    let y=draw(generator,prior,b,right_tape,right,expected,Ghost(epochs),Ghost(archive));
    emit::<A,N,P>(port,&x,&y);
    (x,y)
}
// Capture the actual pre-draw signed statements from this very port. Neither
// the copied inventory nor any signature oracle is passed to the generator.
pub fn recorded<G:Generator,A:Authority,N:Initiator>(generator:&G,prior:&[u8],port:&mut crate::probe::Journal,
    left:&mut Attested<A,N>, right:&mut Attested<A,N>, expected:policy::Policy,
    a:&[u8;32],b:&[u8;32],left_tape:&[u8],right_tape:&[u8],
    Ghost(epochs):Ghost<Seq<Epoch>>,Ghost(archive):Ghost<Archive>) -> (result:(Vec<Vec<u8>>,Option<Seen>,Option<Seen>))
    ensures crate::inventory::view(result.0@)==crate::inventory::messages(old(port).calls()),
        crate::joint_charge::complete(old(port).calls(),crate::inventory::view(result.0@)),
        final(port).calls()==log(old(port).calls(),result.1,result.2),
        result.1.is_some() ==> result.1.unwrap().sound::<A,N>() && result.1.unwrap().nonce==*a,
        result.2.is_some() ==> result.2.unwrap().sound::<A,N>() && result.2.unwrap().nonce==*b,
{
    let inv=crate::inventory::capture(port);
    let (x,y)=run(generator,prior,port,left,right,expected,a,b,left_tape,right_tape,Ghost(epochs),Ghost(archive));
    (inv,x,y)
}

}
