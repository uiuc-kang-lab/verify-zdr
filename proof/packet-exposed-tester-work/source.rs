// Staged inside the pinned RFC 8439 numerical module, where its symbols unfold.
verus! {
pub proof fn all_counters(key:Seq<u8>,ctr:u32)
    ensures block(key,ctr)==crate::blocks::real_block(key,0,ctr) {
    reveal(block);reveal(crate::blocks::real_block);
    let s=crate::primitive::initial(key,0).update(12,ctr);
    assert(s=~=initial(key,ctr));
    assert(block(key,ctr)=~=crate::blocks::real_block(key,0,ctr));
}
pub proof fn tag_bytes(key:Seq<u8>,body:Seq<u8>)
    ensures tag(key,body)==digits(crate::wire::offset(key,body)+crate::wire::pad(key),16) { reveal(tag); }
}
