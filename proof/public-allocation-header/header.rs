// Public header bytes are determined by a timed allocation permit. The
// protected receiver is absent, including during interrupted writes.
verus! {
pub(crate) fn from_extent<I:Io>(owner:usize,size:u32,out:&I)->(h:Header)
    ensures h.owner()==owner,h.size()==size,h.wire()==offer::word_bytes(size),h.done()==0,
        h.cursor(out.observed()),h.base()==out.observed(),h.packet()==Seq::<u8>::empty(),
{
    let mut wire=[0u8;4];
    offer::write_word(&mut wire,0,size);
    assert(wire@.subrange(0,4) =~= wire@);
    Header{owner,wire,size,done:0,packet:Ghost(Seq::empty()),base:Ghost(out.observed())}
}
pub(crate) fn bind_posted(mut h:Header,packet:&[u8])->(next:Header)
    requires h.valid(),packet.len()==h.size(),
    ensures next.owner()==h.owner(),next.size()==h.size(),next.wire()==h.wire(),next.done()==h.done(),
        next.base()==h.base(),next.valid(),next.packet()==packet@,
{ h.packet=Ghost(packet@);h }
}
verus! {
pub(crate) fn matches_public(h:&Header,owner:usize,len:usize)->(b:bool)
    ensures b==(owner==h.owner() && len==h.size()),
{owner==h.owner && len==h.size as usize}
}
