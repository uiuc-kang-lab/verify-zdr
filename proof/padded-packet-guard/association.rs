//! Source-sized operands of the public packet guard at the documented profile.
use super::{Input,padded_uniform as guard,uniform as legacy,operations as op,submission};
use submission::Direction;
use confined_boundary::{noise_nk::{Primitives,Channel},composition::Transport};
#[cfg(verus_keep_ghost)]
use confined_boundary::{packet_game as packet,freshness::Nonces};
use vstd::prelude::*;

verus! {
pub open spec fn outbound(d:Direction)->Input {
    if d==Direction::Initiator {Input::InitiatorSend}else{Input::ResponderSend}
}
pub open spec fn inbound(d:Direction)->Input {
    if d==Direction::Initiator {Input::ResponderReceive}else{Input::InitiatorReceive}
}
pub open spec fn cap(d:Direction)->u32 {if d==Direction::Initiator {16392}else{61440}}
pub open spec fn selected(d:Direction,raw:Seq<u8>,known:bool,bit:bool)->Seq<u8> {
    if known || bit {raw} else {submission::alternate(d,packet::zero(raw))}
}
pub proof fn operands(d:Direction,raw:Seq<u8>,known:bool,bit:bool)
    requires guard::fits(outbound(d),raw.len()),
    ensures ({
        let m=selected(d,raw,known,bit);
        &&& m.len()==raw.len() && packet::zero(m)==packet::zero(raw)
        &&& guard::fits(outbound(d),m.len()) && guard::fits(inbound(d),m.len()+16)
        &&& !legacy::fits(outbound(d),m.len()) && !legacy::fits(inbound(d),m.len()+16)
        &&& m==if known||bit {raw} else {submission::public_dummy(d,cap(d))}
        &&& !guard::fits(outbound(d),(raw.len()-1) as nat) && !guard::fits(outbound(d),raw.len()+1)
        &&& !guard::fits(inbound(d),raw.len()+15) && !guard::fits(inbound(d),raw.len()+17)
    }) {
    submission::equations(d,raw);
    packet::zero_lengths(selected(d,raw,known,bit),raw);
    assert(packet::zero(raw) =~= Seq::new(raw.len(),|_:int|0u8));
}

pub proof fn admitted_branch(w:super::Wire,bit:bool)
    requires guard::safe(w),w.call.channel==Input::InitiatorSend || w.call.channel==Input::ResponderSend,
    ensures match w.body {
        super::arguments::Value::Send(raw,use_original,counter)=>{
            let d=if w.call.channel==Input::InitiatorSend{Direction::Initiator}else{Direction::Responder};
            let m=selected(d,raw,use_original,bit);
            &&& packet::zero(m)==packet::zero(raw) && guard::fits(w.call.channel,m.len())
            &&& guard::fits(inbound(d),m.len()+16)
            &&& (counter==0 && packet::zero(raw)==packet::zero(m))==(counter==0)
            &&& m==if use_original || bit {raw}else{submission::public_dummy(d,cap(d))}
        }, _=>false,
    },
{
    if let super::arguments::Value::Send(raw,known,n)=w.body {
        operands(if w.call.channel==Input::InitiatorSend{Direction::Initiator}else{Direction::Responder},raw,known,bit);
    }
}

pub fn seal<P:Primitives>(ch:&mut Channel<P>,k:&op::Kind,record:&[u8],scratch:&mut[u8],wire:&mut[u8])
    ->(ok:bool)
    ensures ok ==> ({
        let d=if op::resp(*k){Direction::Responder}else{Direction::Initiator};
        let m=final(ch).sent().last();
        &&& guard::fits(outbound(d),m.len())
        &&& guard::fits(inbound(d),final(wire)@.skip(4).len())
        &&& final(wire)@==packet::packet_frame(P::seal_model(old(ch).send_key(),0,Seq::empty(),m))
        &&& forall|known:bool,bit:bool| #[trigger] selected(d,m,known,bit).len()==m.len()
            && guard::fits(outbound(d),selected(d,m,known,bit).len())
    }),
{
    let capacity=match k {op::Kind::Request=>16392u32,op::Kind::Response(_)=>61440u32};
    let ok=op::send(ch,k,capacity,record,scratch,wire);
    proof {
        if ok {
            let d=if op::resp(*k){Direction::Responder}else{Direction::Initiator};
            let m=ch.sent().last();
            assert(guard::fits(outbound(d),m.len()));
            assert forall|known:bool,bit:bool| #[trigger] selected(d,m,known,bit).len()==m.len()
                && guard::fits(outbound(d),selected(d,m,known,bit).len()) by {operands(d,m,known,bit);}
        }
    }
    ok
}

pub proof fn opened(k:op::Kind,wire:Seq<u8>,scratch:nat,dest:nat)
    requires op::open_ready(k,cap(if op::resp(k){Direction::Responder}else{Direction::Initiator}),wire,scratch,dest),
    ensures guard::fits(inbound(if op::resp(k){Direction::Responder}else{Direction::Initiator}),wire.skip(4).len()),
{}

pub fn receive<P:Primitives>(ch:&mut Channel<P>,k:&op::Kind,wire:&[u8],scratch:&mut[u8],dest:&mut[u8])
    ->(out:Option<usize>)
    ensures final(ch).open_calls()>old(ch).open_calls() ==> {
        let d=if op::resp(*k){Direction::Responder}else{Direction::Initiator};
        &&& guard::fits(inbound(d),wire@.skip(4).len())
        &&& !legacy::fits(inbound(d),wire@.skip(4).len())
    },
{
    let capacity=match k {op::Kind::Request=>16392u32,op::Kind::Response(_)=>61440u32};
    op::open(ch,k,capacity,wire,scratch,dest)
}
}
