// Included in the checked production client module alongside the ghost approval cut.
verus! {
pub open spec fn public_limits(bytes:Seq<u8>)->bool {
    &&& 0 < offer::word(bytes,164) <= offer::MAX_APPLICATION
    &&& 0 < offer::word(bytes,168) <= offer::MAX_APPLICATION
}
pub open spec fn public_configuration<P:Primitives>(bytes:Seq<u8>)->bool {
    bytes.subrange(132,164) == P::digest(preimage::configuration_input(
        offer::word(bytes,164) as u32,offer::word(bytes,168) as u32))@
}
pub open spec fn deployment_matches(bytes:Seq<u8>,expected:policy::Policy)->bool {
    &&& bytes.subrange(36,68)==expected.deployment@[0]@
    &&& bytes.subrange(68,100)==expected.deployment@[1]@
    &&& bytes.subrange(100,132)==expected.deployment@[2]@
    &&& bytes.subrange(132,164)==expected.deployment@[3]@
}
pub open spec fn publicly_rejected<P:Primitives>(bytes:Seq<u8>,expected:policy::Policy)->bool {
    !offer::valid(bytes) || !public_limits(bytes) || !public_configuration::<P>(bytes)
        || !deployment_matches(bytes,expected)
}
pub open spec fn wire_binding<P:Primitives>(bytes:Seq<u8>,nonce:&[u8;32])->[u8;32] {
    P::digest(preimage::BINDING@ + preimage::NOISE@ + nonce@ + bytes.subrange(4,36)
        + P::digest(preimage::DEPLOYMENT@ + bytes.subrange(36,164))@)
}
pub proof fn deployment_agreement(w:Seq<u8>,o:offer::Offer,p:policy::Policy)
    requires offer::matches_offer(w,o),
    ensures deployment_matches(w,p) == (forall|i:int| 0<=i<4 ==> #[trigger] o.deployment@[i]==p.deployment@[i]),
{
    if deployment_matches(w,p) {
        assert forall|i:int| 0<=i<4 implies #[trigger] o.deployment@[i]==p.deployment@[i] by {
            assert(i==0 || i==1 || i==2 || i==3);
            assert(o.deployment@[i]@ == p.deployment@[i]@);
            assert(o.deployment@[i] =~= p.deployment@[i]);
        }
    }
}
pub open spec fn wire_allows<P:Primitives>(w:Seq<u8>,p:policy::Policy,n:&[u8;32],c:Claims)->bool {
    deployment_matches(w,p) && approved_claims(p,p.deployment,c,&wire_binding::<P>(w,n))
}
pub open spec fn policy_outcome<P:Primitives>(w:Seq<u8>,p:policy::Policy,n:&[u8;32],pass:bool)->bool {
    exists|c:Claims| #[trigger] P::authenticated(w.skip(176),c) && wire_allows::<P>(w,p,n,c)==pass
}
pub open spec fn public_approval_cut<P:Primitives>(bytes:Seq<u8>,expected:policy::Policy,nonce:&[u8;32],cut:ApprovalCut)->bool {
    &&& cut is Policy ==> policy_outcome::<P>(bytes,expected,nonce,false)
    &&& (cut is Build || cut is Initiate || cut is Approved) ==> policy_outcome::<P>(bytes,expected,nonce,true)
    &&& (cut is Decode) == !offer::valid(bytes)
    &&& (cut is Limits) == (offer::valid(bytes) && !public_limits(bytes))
    &&& (cut is Configuration) == (offer::valid(bytes) && public_limits(bytes) && !public_configuration::<P>(bytes))
    &&& (cut is Policy || cut is Build || cut is Initiate || cut is Approved) ==>
        exists|c:Claims| #[trigger] P::authenticated(bytes.skip(176),c)
    &&& (cut is Build || cut is Initiate || cut is Approved) ==>
        exists|c:Claims| #[trigger] P::authenticated(bytes.skip(176),c) && c.binding==wire_binding::<P>(bytes,nonce)
    &&& (cut is Build || cut is Initiate || cut is Approved) ==> deployment_matches(bytes,expected)
}
}

verus! {
pub proof fn approved_noise_inputs<C:Primitives>(expected:policy::Policy,wire:Seq<u8>,nonce:&[u8;32],
    a:Accepted<C::Handshake>,first:Seq<u8>)
    requires accepted::<C>(expected,wire,nonce,a,first),
    ensures a.state().endpoint()==handshake::Endpoint::Client,a.state().stage()==1,
        a.state().transcript()[0]==first,a.state().session().key@==wire.subrange(4,36),
        a.state().session().binding==wire_binding::<C>(wire,nonce),
{
    let approval=a.approval();
    assert(preimage::deployment_input(&approval.deployment) =~= preimage::DEPLOYMENT@+wire.subrange(36,164));
}
}
