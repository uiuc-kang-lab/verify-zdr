// Verified byte-window packing and full public-width decomposition sweep.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

verus! {
#[derive(Clone, Copy)]
#[repr(C)]
struct Slot {
    scalar: u32,
    length: u32,
    parts: [u32; 4],
}

exec const EMPTY: Slot = Slot { scalar: 0, length: 0, parts: [0; 4] };
struct Batch([Slot; TEMPLATE_BYTES]);

#[verifier::opaque]
spec fn packed_scalar(bytes:Seq<u8>,used:usize,i:int,cp:u32)->bool {
    let window=bytes.subrange(i,i+4);
    &&& i>=used || vstd::utf8::is_continuation_byte(bytes[i]) ==> cp==byte_slots::INACTIVE
    &&& i<used && vstd::utf8::valid_first_scalar(window) ==> cp==vstd::utf8::decode_first_scalar(window)
}

#[inline(never)]
fn pack(bytes:&[u8;TEMPLATE_BYTES+3],used:usize,batch:&mut Batch)
    ensures forall|i:int| 0<=i<TEMPLATE_BYTES ==> packed_scalar(bytes@,used,i,#[trigger] final(batch).0@[i].scalar),
{
    for (i,slot) in it: batch.0.iter_mut().enumerate()
        invariant forall|j:int| #![auto] 0<=j<it.index() ==>
            packed_scalar(bytes@,used,j,final(it.seq()[j].1).scalar),
    {
        proof {assert(seq![bytes@[i as int],bytes@[i+1],bytes@[i+2],bytes@[i+3]] =~= bytes@.subrange(i as int,i+4));}
        slot.scalar=byte_slots::scalar([bytes[i],bytes[i+1],bytes[i+2],bytes[i+3]],i<used);
        assert(packed_scalar(bytes@,used,i as int,slot.scalar)) by {reveal(packed_scalar);}
    }
    assert forall|i:int| 0<=i<TEMPLATE_BYTES implies packed_scalar(bytes@,used,i,#[trigger] batch.0@[i].scalar) by {}
}

spec fn scanned(slot:Slot)->bool {
    &&& forall|j:int| 0<=j<4 ==> #[trigger] slot.parts@[j]==super::decomposition_scan::lane(DECOMPOSITIONS@,slot.scalar,j)
    &&& 1<=slot.length<=4
    &&& super::decomposition_value(slot.scalar)==Ok(slot.parts@.take(slot.length as int))
}

#[inline(never)]
fn scan_all(batch:&mut Batch)
    requires super::decomposition_scan::schema(DECOMPOSITIONS@),
    ensures forall|i:int| 0<=i<TEMPLATE_BYTES ==> scanned(#[trigger] final(batch).0@[i]) &&
        final(batch).0@[i].scalar==old(batch).0@[i].scalar,
{
    for slot in it: batch.0.iter_mut()
        invariant
            super::decomposition_scan::schema(DECOMPOSITIONS@),
            forall|j:int| #![auto] 0<=j<it.index() ==> scanned(*final(it.seq()[j])),
            forall|j:int| #![auto] 0<=j<it.index() ==> final(it.seq()[j]).scalar==it.seq()[j].scalar,
    {
        slot.length=scan(DECOMPOSITIONS,slot.scalar,&mut slot.parts) as u32;
        assert(scanned(*slot));
    }
    assert forall|i:int| 0<=i<TEMPLATE_BYTES implies scanned(#[trigger] batch.0@[i]) &&
        batch.0@[i].scalar==old(batch).0@[i].scalar by {}
}
}

#[cfg(verus_keep_ghost)]
use vstd::utf8;
verus! {
// Interpret the same inactive sentinel that the executable consumer skips.
spec fn slot_text(slots:Seq<Slot>,i:int)->Seq<char>
    recommends 0<=i<=slots.len()
    decreases slots.len()-i,
{
    if i<0 || i>=slots.len() { Seq::empty() }
    else if slots[i].scalar==byte_slots::INACTIVE {slot_text(slots,i+1)}
    else {seq![slots[i].scalar as char]+slot_text(slots,i+1)}
}

proof fn skip_empty(slots:Seq<Slot>,i:int,end:int)
    requires 0<=i<=end<=slots.len(),
        forall|j:int| i<=j<end ==> #[trigger] slots[j].scalar==byte_slots::INACTIVE,
    ensures slot_text(slots,i)==slot_text(slots,end),
    decreases end-i,
{
    if i<end {skip_empty(slots,i+1,end);}
}

proof fn packed_suffix(bytes:Seq<u8>,used:usize,slots:Seq<Slot>,i:int)
    requires 0<=i<=used<=slots.len(),slots.len()+3==bytes.len(),
        utf8::valid_utf8(bytes.subrange(i,used as int)),
        forall|j:int| 0<=j<slots.len() ==> packed_scalar(bytes,used,j,#[trigger] slots[j].scalar),
    ensures slot_text(slots,i)==utf8::decode_utf8(bytes.subrange(i,used as int)),
        forall|j:int| i<=j<slots.len() && #[trigger] slots[j].scalar!=byte_slots::INACTIVE ==> slots[j].scalar==(slots[j].scalar as char) as u32,
    decreases used-i,
{
    let remaining=bytes.subrange(i,used as int);
    if i==used {
        assert forall|j:int| i<=j<slots.len() implies #[trigger] slots[j].scalar==byte_slots::INACTIVE by {
            reveal(packed_scalar);
        }
        skip_empty(slots,i,slots.len() as int);
        assert(utf8::decode_utf8(remaining)==Seq::<char>::empty());
    } else {
        let width=utf8::length_of_first_scalar(remaining);
        let window=bytes.subrange(i,i+4);
        assert(1<=width<=4 && width<=remaining.len());
        assert forall|j:int| 0<=j<width implies window[j]==remaining[j] by {};
        assert(utf8::valid_first_scalar(window));
        assert(utf8::decode_first_scalar(window)==utf8::decode_first_scalar(remaining));
        assert(slots[i].scalar==utf8::decode_first_scalar(remaining)) by {reveal(packed_scalar);}
        assert forall|j:int| i+1<=j<i+width implies #[trigger] slots[j].scalar==byte_slots::INACTIVE by {
            assert(bytes[j]==remaining[j-i]);
            reveal(packed_scalar);
        }
        skip_empty(slots,i+1,i+width);
        assert(bytes.subrange(i+width,used as int) =~= utf8::pop_first_scalar(remaining));
        packed_suffix(bytes,used,slots,i+width);
        utf8::decode_utf8_encode_utf8(remaining);
        utf8::encode_utf8_first_scalar(utf8::decode_utf8(remaining));
        assert(slots[i].scalar==utf8::decode_utf8(remaining)[0] as u32);
        assert(slots[i].scalar!=byte_slots::INACTIVE);
        assert(slot_text(slots,i)==seq![slots[i].scalar as char]+slot_text(slots,i+1));
        assert(utf8::decode_utf8(remaining)==seq![slots[i].scalar as char]+utf8::decode_utf8(utf8::pop_first_scalar(remaining)));
    }
}

proof fn packed_text(bytes:Seq<u8>,used:usize,slots:Seq<Slot>)
    requires used<=slots.len(),slots.len()+3==bytes.len(),
        utf8::valid_utf8(bytes.take(used as int)),
        forall|j:int| 0<=j<slots.len() ==> packed_scalar(bytes,used,j,#[trigger] slots[j].scalar),
    ensures slot_text(slots,0)==utf8::decode_utf8(bytes.take(used as int)),
        forall|j:int| 0<=j<slots.len() && #[trigger] slots[j].scalar!=byte_slots::INACTIVE ==> slots[j].scalar==(slots[j].scalar as char) as u32,
{
    assert(bytes.subrange(0,used as int) =~= bytes.take(used as int));
    packed_suffix(bytes,used,slots,0);
}
}
