//! Sequential issued response submission and confirmation on the same retained frame.
use confined_boundary::{effects::{self,Io,Hash},noise_nk::Primitives};
#[cfg(verus_keep_ghost)]
use confined_boundary::{records,packet_game};
use crate::{issued,operations as op,receipt};
use vstd::prelude::*;

verus! {
#[derive(PartialEq,Eq)]
pub enum Result { SealRejected, WriteFailed, ReceiptRejected, Confirmed }

pub open spec fn issued_frame<P:Primitives>(pending:issued::Pending<P>,record:Seq<u8>,wire:Seq<u8>)->bool {
    let c=wire.skip(4);
    let n=op::plain(op::Kind::Response(pending.identifier()),pending.response_limit());
    &&& records::response_valid(record,pending.opened_record().subrange(1,9),pending.response_limit() as usize)
    &&& c.len()==n+16 && wire==packet_game::packet_frame(c)
    &&& exists|p:Seq<u8>| p.len()==n && p.subrange(4,4+record.len() as int)==record
        && c==#[trigger] P::seal_model(pending.transport().send_key(),0,Seq::empty(),p)
}
pub fn respond<P:Primitives,I:Io,D:Hash>(pending:issued::Pending<P>,io:&mut I,record:&[u8],
    scratch:&mut[u8],wire:&mut[u8])->(result:Result)
    requires pending.valid(),
    ensures op::zero(final(scratch)@),
        result!=Result::SealRejected ==> issued_frame(pending,record@,final(wire)@),
        match result {
            Result::SealRejected=>op::zero(final(wire)@) && final(io).observed()==old(io).observed() && final(io).received()==old(io).received(),
            Result::WriteFailed=>effects::extension(old(io).observed(),final(io).observed(),final(wire)@)
                && final(io).received()==old(io).received(),
            Result::ReceiptRejected=>final(io).observed()==old(io).observed()+final(wire)@,
            Result::Confirmed=>final(io).observed()==old(io).observed()+final(wire)@
                && final(io).received()==old(io).received()+effects::frame(D::digest(final(wire)@.skip(4))@),
        },
{
    if !issued::send_response(pending,record,scratch,wire) {return Result::SealRejected;}
    let frame:&[u8]=wire;
    let cipher=&frame[4..];
    proof {assert(effects::frame(cipher@)==frame@);}
    if effects::write_frame(io,cipher,cipher.len()).is_err() {return Result::WriteFailed;}
    if receipt::confirm::<I,D>(io,frame) {Result::Confirmed}else{Result::ReceiptRejected}
}
}
