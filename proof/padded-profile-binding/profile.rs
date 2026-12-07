use vstd::prelude::*;
use crate::{client,offer,other_preimage,other_server,policy,preimage};

verus! {
pub proof fn domains_differ(q:u32,r:u32,other_q:u32,other_r:u32)
    ensures preimage::configuration_input(q,r)!=other_preimage::configuration_input(other_q,other_r),
{
    assert(preimage::configuration_input(q,r).len()!=other_preimage::configuration_input(other_q,other_r).len());
}

// This projection follows a successful start and serialization by the opposite profile.
pub fn check_foreign<C:client::Primitives,S:other_server::Primitives>(
    checker:&mut C,expected:policy::Policy,nonce:&[u8;32],encoded:&[u8],first:&mut[u8;48],
    Ghost(started):Ghost<other_server::Started<S::Handshake>>,Ghost(deployment):Ghost<[[u8;32];4]>,
    Ghost(q):Ghost<u32>,Ghost(r):Ghost<u32>,
) ->(result:Option<client::Accepted<C::Handshake>>)
    requires other_server::bound::<S>(started,nonce,&deployment,q,r),started.encoded(encoded@),
        C::digest(preimage::configuration_input(q,r))!=S::digest(other_preimage::configuration_input(q,r)),
    ensures result.is_none(),
{
    let result=client::approve(checker,expected,nonce,encoded,first);
    proof {
        other_server::offered_profile::<S>(started,nonce,&deployment,q,r,encoded@);
        if result.is_some() {
            client::accepted_binding::<C>(expected,encoded@,nonce,result.unwrap(),first@);
            let a=result.unwrap().approval();
            assert(a.max_request==q && a.max_response==r);
            assert(a.deployment@[3]@==deployment@[3]@);
            assert(a.deployment@[3] =~= deployment@[3]);
        }
    }
    result
}
}
