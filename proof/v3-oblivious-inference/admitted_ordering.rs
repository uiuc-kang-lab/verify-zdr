// Canonical callers have already proved the decomposition fits in 165 slots.
verus! {
#[inline(never)]
pub(crate) fn admitted(bytes: &[u8; TEMPLATE_BYTES + 3], length: usize, chars: &mut [u32])
    -> (n: usize)
    requires
        decomposition_scan::schema(super::DECOMPOSITIONS@),
        length <= TEMPLATE_BYTES, utf8::valid_utf8(bytes@.take(length as int)),
        decompose_from(utf8::decode_utf8(bytes@.take(length as int)), Seq::empty(), 165).is_ok(),
        old(chars).len() >= 165,
    ensures
        final(chars).len() == old(chars).len(), n <= 165,
        decompose_from(utf8::decode_utf8(bytes@.take(length as int)), Seq::empty(), 165)
            == Ok(final(chars)@.take(n as int)),
        decompose_from(utf8::decode_utf8(bytes@.take(length as int)), Seq::empty(),
                       final(chars)@.len()) == Ok(final(chars)@.take(n as int)),
{
    let mut batch = Batch([EMPTY; TEMPLATE_BYTES]);
    pack(bytes, length, &mut batch);
    let ghost packed = batch.0@;
    scan_all(&mut batch);
    let (n, _) = fold_batch(&batch, chars);
    proof {
        let slots = batch.0@;
        assert forall|i:int| 0 <= i < 133 implies packed_scalar(bytes@,length,i,#[trigger] slots[i].scalar) by {
            assert(slots[i].scalar == packed[i].scalar);
        }
        packed_text(bytes@,length,slots);
        model(slots,0,165);
        model(slots,0,chars@.len());
        let total = candidates(slots,532);
        reveal(insert_many);
        assert(total.len() <= 165);
        inserted_length(Seq::empty(),total,total.len());
        assert(kept(total) == all(total));
        assert(chars@.take(n as int) =~= all(total));
    }
    n
}
}
