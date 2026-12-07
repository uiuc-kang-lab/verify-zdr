// Wider projection of the issuer's existing closed predicates, in its defining module.
verus! {
pub proof fn wire_fields<S:Primitives>(s:Started<S::Handshake>,nonce:&[u8;32],d:&[[u8;32];4],
    q:u32,r:u32,b:Seq<u8>)
    requires bound::<S>(s,nonce,d,q,r),s.encoded(b),
    ensures b.subrange(36,68)==d@[0]@,b.subrange(68,100)==d@[1]@,b.subrange(100,132)==d@[2]@,
        b.subrange(132,164)==d@[3]@,offer::word(b,164)==q,offer::word(b,168)==r,
        d@[3]==S::digest(preimage::configuration_input(q,r)),
{}
}
