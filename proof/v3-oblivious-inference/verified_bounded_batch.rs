// Included in the opt-in staged normalization module after its batch definitions.
#[cfg(verus_keep_ghost)]
use super::{decompose_from, insert_many};
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub(super) fn bounded(text:&str,chars:&mut [u32])->(result:Result<usize,TokenizerError>)
    requires text.spec_bytes().len()<=TEMPLATE_BYTES,
    ensures final(chars).len()==old(chars).len(),
        match result {
            Ok(n)=>n<=final(chars).len() && decompose_from(text@,Seq::empty(),final(chars).len() as nat)==Ok(final(chars)@.take(n as int)),
            Err(e)=>decompose_from(text@,Seq::empty(),final(chars).len() as nat)==Err(e),
        },
{
    // An ordinary Rust constant assertion rejects a build with an invalid table.
    if !super::ENROLLED_SCHEMA {return super::decompose_text(text,chars);}
    let mut bytes=[0u8;TEMPLATE_BYTES+3];
    bytes[..text.len()].copy_from_slice(text.as_bytes());
    assert(bytes@.take(text.spec_bytes().len() as int) =~= text.spec_bytes());
    proof {utf8::encode_utf8_valid_utf8(text@);utf8::encode_utf8_decode_utf8(text@);}
    let result=guarded(&bytes,text.len(),chars);
    bytes=[0;TEMPLATE_BYTES+3];
    core::hint::black_box(&bytes);
    result
}

#[inline(never)]
pub(super) fn guarded(bytes:&[u8;TEMPLATE_BYTES+3],length:usize,chars:&mut [u32])->(result:Result<usize,TokenizerError>)
    requires length<=TEMPLATE_BYTES, utf8::valid_utf8(bytes@.take(length as int)),
        super::decomposition_scan::schema(DECOMPOSITIONS@),
    ensures final(chars).len()==old(chars).len(),
        match result {
            Ok(n)=>n<=final(chars).len() && decompose_from(utf8::decode_utf8(bytes@.take(length as int)),Seq::empty(),final(chars).len() as nat)==Ok(final(chars)@.take(n as int)),
            Err(e)=>decompose_from(utf8::decode_utf8(bytes@.take(length as int)),Seq::empty(),final(chars).len() as nat)==Err(e),
        },
{
    let mut batch=Batch([EMPTY;TEMPLATE_BYTES]);
    pack(bytes,length,&mut batch);
    scan_all(&mut batch);
    proof {packed_text(bytes@,length,batch.0@);}
    let ghost slots=batch.0@;
    let ghost model=decompose_from(slot_text(slots,0),Seq::empty(),chars.len() as nat);
    let mut used=0;
    assert(chars@.take(0) =~= Seq::<u32>::empty());
    for slot in it: batch.0.iter()
        invariant utf8::valid_utf8(bytes@.take(length as int)),
            model==decompose_from(utf8::decode_utf8(bytes@.take(length as int)),Seq::empty(),old(chars).len() as nat),
            slots.len()==TEMPLATE_BYTES, it.seq().len()==slots.len(),
            forall|k:int| 0<=k<slots.len() ==> *#[trigger] it.seq()[k]==slots[k],
            used<=chars.len(),chars.len()==old(chars).len(),
            model==decompose_from(slot_text(slots,it.index()),chars@.take(used as int),chars.len() as nat),
            forall|j:int| 0<=j<TEMPLATE_BYTES ==> scanned(#[trigger] slots[j]),
            forall|j:int| 0<=j<TEMPLATE_BYTES && #[trigger] slots[j].scalar!=byte_slots::INACTIVE ==> slots[j].scalar==(slots[j].scalar as char) as u32,
    {
        assert(*slot==slots[it.index()]);
        if slot.scalar==byte_slots::INACTIVE {continue;}
        let ghost j=it.index();
        let ghost tail=slot_text(slots,j+1);
        let ghost text=slot_text(slots,j);
        assert(text==seq![slot.scalar as char]+tail);
        assert(text.drop_first() =~= tail);
        proof {reveal(decompose_from);}
        let length=slot.length as usize;
        if length>chars.len()-used {return Err(TokenizerError::ScratchTooSmall);}
        let ghost initial=chars@.take(used as int);
        let ghost start=used;
        let ghost row=slot.parts@.take(length as int);
        proof {reveal(insert_many);}
        for &part in parts: slot.parts[..length].iter()
            invariant parts.seq().len()==length, row.len()==length,
                forall|k:int| 0<=k<length ==> *#[trigger] parts.seq()[k]==row[k],
                chars.len()==old(chars).len(), start+length<=chars.len(),
                used==start+parts.index(), chars@.take(used as int)==insert_many(initial,row,parts.index() as nat),
        {
            push_ordered(part,chars,&mut used);
            proof {reveal(insert_many);}
        }
    }
    proof {reveal(decompose_from);}
    Ok(used)
}
}
