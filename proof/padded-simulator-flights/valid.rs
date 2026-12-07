verus! {
pub proof fn bound_valid<S:Primitives>(h:Started<S::Handshake>,k:&[u8;32],d:&[[u8;32];4],q:u32,r:u32)
    requires bound::<S>(h,k,d,q,r), ensures h.valid(), {}
}
