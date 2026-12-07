//! Exact decoded record for an intact first-use packet from either stock arm.
use crate::{Direction,admitted,codec,stock,noise_nk::{Channel,Primitives},operations as op};
use confined_boundary::composition::Transport;
use vstd::prelude::*;
verus! {
pub open spec fn kind(d:Direction)->op::Kind {
    match d {Direction::Initiator=>op::Kind::Request,Direction::Responder=>op::Kind::Response([0u8,0,0,0,0,0,0,0])}
}
pub open spec fn decodes(d:Direction,cap:u32,m:Seq<u8>,r:Seq<u8>)->bool {
    codec::formatted(m,r,cap,crate::response(d)) && op::valid(kind(d),cap,r)
}
// Produce both actual stock operands and identify the validated record of the selected one.
pub fn operand(d:Direction,cap:u32,record:&[u8],original:bool)->(m:Vec<u8>)
    requires stock::supported(d,cap),admitted(d,cap,stock::zero_id(),record@),
    ensures decodes(d,cap,m@,if original{record@}else{stock::stock_record(d)}),
        !original ==> m@==stock::public_operand(d,cap),
{
    let (left,right)=stock::submit(d,cap,record);
    proof {
        let zero=[0u8,0,0,0,0,0,0,0];
        assert(zero@ =~= stock::zero_id());
        if d==Direction::Responder {
            let r=stock::stock_record(d);
            assert forall|i:int|0<=i<8 implies #[trigger] r[i+1]==zero@[i] by {}
        }
    }
    if original{left}else{right}
}
proof fn header(n:u32,p:Seq<u8>) ensures confined_boundary::offer::word(confined_boundary::offer::word_bytes(n)+p,0)==n {
    assert(((n>>24) as u8) as u32*16777216u32+((n>>16) as u8) as u32*65536u32+
        ((n>>8) as u8) as u32*256u32+(n as u8) as u32==n) by(bit_vector);
}
// The body is the actual call. Ghost parameters express the caller's selected arm and record.
pub fn intact<P:Primitives>(ch:&mut Channel<P>,d:Direction,cap:u32,wire:&[u8],
    scratch:&mut[u8],dest:&mut[u8],Ghost(m):Ghost<Seq<u8>>,Ghost(r):Ghost<Seq<u8>>)->(n:Option<usize>)
    requires decodes(d,cap,m,r),!old(ch).failed(),!old(ch).receive_used(),
        old(ch).receive_key().len()==32,
        old(scratch).len()==m.len(),old(dest).len()+4>=m.len(),
        wire@==confined_boundary::packet_game::packet_frame(crate::numeric::seal(old(ch).receive_key(),m)),
        P::open_model(old(ch).receive_key(),0,Seq::empty(),wire@.skip(4))==
            crate::numeric::open(old(ch).receive_key(),wire@.skip(4)),
    ensures n matches Some(l) && l==r.len() && final(dest)@.take(l as int)==r && op::zero(final(dest)@.skip(l as int)),
        final(ch).received()==old(ch).received().push(m) && final(ch).receive_used() && !final(ch).failed(),
        op::zero(final(scratch)@),
{
    let k=match d {Direction::Initiator=>op::Kind::Request,Direction::Responder=>op::Kind::Response([0u8,0,0,0,0,0,0,0])};
    proof {
        let key=ch.receive_key();
        crate::numeric::first_packet(key,m);
        let c=crate::numeric::seal(key,m);
        header(c.len() as u32,c);
        assert(wire@.skip(4) =~= c);
        assert(op::open_ready(k,cap,wire@,scratch.len() as nat,dest.len() as nat));
    }
    let n=op::open(ch,&k,cap,wire,scratch,dest);
    proof {
        assert(ch.received().last()==m);
        assert(codec::formatted(ch.received().last(),r,cap,op::resp(k)));
    }
    n
}
}
