verus! {
pub proof fn accepted_first<P:Primitives>(expected:policy::Policy,encoded:Seq<u8>,nonce:&[u8;32],
    state:Accepted<P::Handshake>,first:Seq<u8>)
    requires accepted::<P>(expected,encoded,nonce,state,first),
    ensures state.first()==first,
{}
}
