//! Fresh source issuance with the affine responder retained by the provider.
use vstd::prelude::*;
use confined_boundary::{handshake::Crypto,offer};
use crate::{preimage,server};
verus! {
pub struct Held<H:Crypto> {started:server::Started<H>,bytes:Vec<u8>}
impl<H:Crypto> Held<H> {
    pub closed spec fn body(&self)->Seq<u8>{self.bytes@}
    pub closed spec fn kept(&self)->server::Started<H>{self.started}
    pub fn advertised(&self)->(bytes:&[u8]) ensures bytes@==self.body(), {self.bytes.as_slice()}
    pub fn resume(self)->(h:server::Started<H>) ensures h==self.kept(), {self.started}
}
pub fn fresh<S:server::Primitives>(p:&mut S,nonce:&[u8;32],deployment:&[[u8;32];4],q:u32,r:u32)
    ->(out:Option<Held<S::Handshake>>)
    ensures out matches Some(h) ==> ({
        let b=h.body();let state=h.kept();let session=state.session();
        &&& server::bound::<S>(state,nonce,deployment,q,r) && offer::valid(b) && state.encoded(b)
        &&& b.subrange(4,36)==session.key@ && b.subrange(68,100)==deployment@[1]@
        &&& S::issued(b.skip(176),session.binding)
        &&& session.binding==S::digest(preimage::binding_input(nonce,&session.key,&S::digest(preimage::deployment_input(deployment))))
    }),
{
    // PADDED_SERVICE_ISSUE
    proof {
        server::offered_binding::<S>(started,nonce,deployment,q,r,offer@);
        server::offered_model_digest::<S>(started,nonce,deployment,q,r,offer@);
        assert(offer@.skip(176) =~= offer@.subrange(176,offer@.len() as int));
    }
    Some(Held{started,bytes:offer})
}
}
