verus! {
/// The encoded deployment fields are needed on both sides of the public approval cut.
pub proof fn opened_fields<P:Primitives>(s:Started<P::Handshake>,challenge:&[u8;32],
    dep:&[[u8;32];4],req:u32,rsp:u32,b:Seq<u8>)
    requires bound::<P>(s,challenge,dep,req,rsp), s.encoded(b),
    ensures dep@[0]@==b.subrange(36,68),dep@[1]@==b.subrange(68,100),
        dep@[2]@==b.subrange(100,132),dep@[3]@==b.subrange(132,164),
{}
}
