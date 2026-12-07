use vstd::prelude::*;
use crate::{duplex_response::{self as duplex,pack},effects::{frame,prefix},offer};

verus! {
proof fn same_word(x:u32,y:u32)
    requires offer::word_bytes(x)==offer::word_bytes(y),
    ensures x==y,
{
    assert(((x>>24) as u8)==((y>>24) as u8));
    assert(((x>>16) as u8)==((y>>16) as u8));
    assert(((x>>8) as u8)==((y>>8) as u8));
    assert((x as u8)==(y as u8));
    assert(x==y) by(bit_vector)
        requires ((x>>24) as u8)==((y>>24) as u8),((x>>16) as u8)==((y>>16) as u8),
            ((x>>8) as u8)==((y>>8) as u8),(x as u8)==(y as u8);
}

/// With bounded, complete frame sequences, a byte prefix decodes to a
/// frame prefix. In particular, two prefixes of equal frame count coincide.
pub proof fn frame_prefix(xs:Seq<Seq<u8>>,ys:Seq<Seq<u8>>)
    requires prefix(pack(xs),pack(ys)),pack(ys).len()<=u32::MAX,
    ensures xs.len()<=ys.len(),xs==ys.take(xs.len() as int),
    decreases xs.len(),
{
    if xs.len()==0 {assert(ys.take(0) =~= xs);}
    else {
        assert(ys.len()>0);
        let x=xs.first();let y=ys.first();let a=pack(xs);let b=pack(ys);
        assert(a.take(4) =~= offer::word_bytes(x.len() as u32));
        assert(b.take(4) =~= offer::word_bytes(y.len() as u32));
        assert(a.take(4) =~= b.take(4));
        same_word(x.len() as u32,y.len() as u32);
        assert(x.len()==y.len());
        let n=4+x.len() as int;
        assert(x =~= a.subrange(4,n));assert(y =~= b.subrange(4,n));
        assert(a.subrange(4,n) =~= b.subrange(4,n));
        assert(pack(xs.skip(1)) =~= a.skip(n));assert(pack(ys.skip(1)) =~= b.skip(n));
        assert(a.skip(n) =~= b.skip(n).take(a.len() as int-n));
        frame_prefix(xs.skip(1),ys.skip(1));
        assert(xs =~= seq![x]+xs.skip(1));
        assert(ys.take(xs.len() as int) =~= seq![y]+ys.skip(1).take(xs.len()-1));
    }
}

pub proof fn three_layout(t:Seq<Seq<u8>>)
    requires t.len()==3,
    ensures pack(t)==frame(t[0])+frame(t[1])+frame(t[2]),
{
    assert(t =~= seq![t[0],t[1],t[2]]);duplex::three(t[0],t[1],t[2]);
}

pub proof fn four_layout(t:Seq<Seq<u8>>)
    requires t.len()==4,
    ensures pack(t)==frame(t[0])+frame(t[1])+frame(t[2])+frame(t[3]),
{
    assert(t =~= seq![t[0],t[1],t[2],t[3]]);duplex::four(t[0],t[1],t[2],t[3]);
}

/// The server has consumed three request-side frames. Its observed response
/// write may initially be just part of its last planned frame. A successful
/// client's three complete inbound frames force that write to be complete.
pub proof fn exchange(client_out:Seq<Seq<u8>>,client_in:Seq<Seq<u8>>,
    service_in:Seq<Seq<u8>>,service_out:Seq<Seq<u8>>,written:Seq<u8>,receipt_wire:Seq<u8>)
    requires client_out.len()==4,client_in.len()==3,service_in.len()==3,service_out.len()==3,
        pack(client_out).len()<=u32::MAX,pack(service_out).len()<=u32::MAX,
        prefix(written,frame(service_out[2])),
        prefix(pack(service_in)+receipt_wire,pack(client_out)),
        prefix(pack(client_in),frame(service_out[0])+frame(service_out[1])+written),
    ensures service_in==client_out.take(3),service_out==client_in,written==frame(service_out[2]),
        prefix(receipt_wire,frame(client_out[3])),
{
    three_layout(service_out);let base=frame(service_out[0])+frame(service_out[1]);
    let plan=pack(service_out);let got=base+written;
    assert(got =~= plan.take(got.len() as int));
    assert(pack(client_in) =~= plan.take(pack(client_in).len() as int));
    frame_prefix(client_in,service_out);
    assert(service_out.take(3) =~= service_out);
    assert(got =~=plan);
    assert(got.skip(base.len() as int) =~=written);
    assert(plan.skip(base.len() as int) =~=frame(service_out[2]));
    let head=pack(service_in);let out=pack(client_out);let total=head+receipt_wire;
    assert(head =~=out.take(head.len() as int));
    frame_prefix(service_in,client_out);
    three_layout(service_in);four_layout(client_out);
    assert(out =~=head+frame(client_out[3]));
    assert(receipt_wire =~=total.skip(head.len() as int));
    assert(out.subrange(head.len() as int,total.len() as int) =~=frame(client_out[3]).take(receipt_wire.len() as int));
    assert(total.skip(head.len() as int) =~=out.subrange(head.len() as int,total.len() as int));
}
}
