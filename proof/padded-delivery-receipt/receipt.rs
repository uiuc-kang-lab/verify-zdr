//! Private output release and the public delivery receipt for a padded response.
#[cfg(verus_keep_ghost)]
use confined_boundary::composition::Transport;
use confined_boundary::{composition::clear,effects::{self,Hash,Io},noise_nk::{Channel,Primitives}};
use crate::operations::{self,Kind};
use vstd::prelude::*;

verus! {
pub fn deliver<P:Primitives,I:Io,D:Hash>(ch:&mut Channel<P>,io:&mut I,id:&[u8;8],cap:u32,
    wire:&[u8],scratch:&mut[u8],output:&mut[u8])->(delivered:Option<usize>)
    ensures operations::zero(final(scratch)@),
        delivered.is_none() ==> operations::zero(final(output)@),
        final(io).received()==old(io).received(),
        effects::extension(old(io).observed(),final(io).observed(),effects::frame(D::digest(wire@.skip(4))@)),
        final(io).observed()!=old(io).observed() ==> final(ch).received().len()==old(ch).received().len()+1
            && wire.len()==4+operations::plain(Kind::Response(*id),cap)+16,
        delivered matches Some(n) ==> n<=final(output).len()
            && operations::valid(Kind::Response(*id),cap,final(output)@.take(n as int))
            && operations::zero(final(output)@.skip(n as int))
            && final(output)@.take(n as int)==final(ch).received().last().subrange(4,4+n as int)
            && final(io).observed()==old(io).observed()+effects::frame(D::digest(wire@.skip(4))@)
            && P::open_model(old(ch).receive_key(),0,Seq::empty(),wire@.skip(4))==Some(final(ch).received().last()),
{
    let Some(n)=operations::open(ch,&Kind::Response(*id),cap,wire,scratch,output) else {
        proof { assert(effects::frame(D::digest(wire@.skip(4))@).take(0) =~= Seq::<u8>::empty()); }
        return None;
    };
    let digest=D::sha256(&wire[4..]);
    if effects::write_frame(io,&digest,32).is_err() {
        clear(output);
        return None;
    }
    Some(n)
}

/// Consume the receipt for the response frame the service retained.
pub fn confirm<I:Io,D:Hash>(io:&mut I,wire:&[u8])->(ok:bool)
    requires wire.len()>=4,
    ensures final(io).observed()==old(io).observed(),
        ok ==> final(io).received()==old(io).received()+effects::frame(D::digest(wire@.skip(4))@),
{
    let mut received=[0u8;32];
    let n=match effects::read_frame(io,&mut received,32) {Ok(n)=>n,Err(_)=>return false};
    if n!=32 {return false;}
    let digest=D::sha256(&wire[4..]);
    proof { assert(received@.take(32) =~= received@); }
    confined_boundary::same_digest(&received,&digest)
}
}
