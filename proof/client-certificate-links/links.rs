use vstd::prelude::*;
use crate::attestation_path as path;
use crate::{p384_signature, offer_qualification as q, attestation_document as doc,
    attestation_acceptance as att, attestation_parser as cose, client_cose_signature as signed,
    nitro_client::Initiator};
verus! {

// Each native comparison consumes one matching octet or immediately rejects.
pub open spec fn compares(a:Seq<u8>, b:Seq<u8>, i:int)->bool
    decreases a.len() as int-i,
{
    if i<0 || i>a.len() || a.len()!=b.len() {false}
    else if i==a.len() {true}
    else {a[i]==b[i] && compares(a,b,i+1)}
}

pub proof fn comparison(a:Seq<u8>, b:Seq<u8>, i:int)
    requires 0<=i<=a.len(), a.len()==b.len(),
    ensures compares(a,b,i)==(a.skip(i)==b.skip(i)),
    decreases a.len() as int-i,
{
    if i<a.len() {
        comparison(a,b,i+1);
        assert(a.skip(i) =~= seq![a[i]]+a.skip(i+1));
        assert(b.skip(i) =~= seq![b[i]]+b.skip(i+1));
        if a.skip(i)==b.skip(i) {
            assert(a[i]==a.skip(i)[0] && b[i]==b.skip(i)[0]);
            assert(a.skip(i+1) =~= a.skip(i).skip(1));
            assert(b.skip(i+1) =~= b.skip(i).skip(1));
        }
    } else {assert(a.skip(i) =~= b.skip(i));}
}

pub open spec fn signed_child<P:path::Primitives>(p:&P, certs:Seq<Seq<u8>>, profiles:Seq<path::Profile>, i:int)->bool {
    &&& 0<=i && i+1<certs.len() && profiles.len()==certs.len()
    &&& path::names_and_ids(certs[i], profiles[i], certs[i+1], profiles[i+1])
    &&& p384_signature::valid(profiles[i+1].signature@)
    &&& p.signature_valid(path::point_bytes(certs[i],profiles[i]),
        P::sha384(path::tbs_bytes(certs[i+1],profiles[i+1])),profiles[i+1].signature@)
}

// The pinned root authenticates the next certificate directly; the last CA authenticates the separate leaf.
pub proof fn certified_edges<P:path::Primitives>(p:&P, root:Seq<u8>, leaf:Seq<u8>, chain:Seq<Seq<u8>>, now:u64, key:Seq<u8>)
    requires path::certified(p,root,leaf,chain,now,key),
    ensures chain.len()>0 && chain.len()<=16 && chain[0]==root &&
        exists|ps:Seq<path::Profile>| ps.len()==chain.len()+1 &&
            key==path::point_bytes(leaf,ps.last()) &&
            forall|i:int| 0<=i<chain.len() ==> #[trigger] signed_child(p,chain.push(leaf),ps,i),
{
    let (ps, lp) = choose|ps:Seq<path::Profile>,lp:path::Profile|
        path::chain_profiles(p,root,chain,now,ps) &&
        path::certificate_profile(leaf,lp) && path::current(lp,now) && path::leaf(lp) &&
        path::link(p,chain.last(),ps.last(),leaf,lp) && key==path::point_bytes(leaf,lp);
    let certs=chain.push(leaf);
    let profiles=ps.push(lp);
    assert forall|i:int| 0<=i<chain.len() implies #[trigger] signed_child(p,certs,profiles,i) by {
        if i+1==chain.len() {
            assert(certs[i]==chain.last() && profiles[i]==ps.last());
            assert(certs[i+1]==leaf && profiles[i+1]==lp);
        } else {
            assert(path::link(p,chain[i],ps[i],chain[i+1],ps[i+1]));
        }
    }
    assert(profiles.last()==lp);
}
pub open spec fn accepted_chain<P:att::Primitives>(a:&q::AtTime<P>,offer:Seq<u8>,now:u64,
    e:cose::Envelope,v:doc::ParsedClaims,key:Seq<u8>)->bool {
    let chain=v.cabundle@.map(|_:int,b:&[u8]| b@);
    &&& cose::original_fields(offer.skip(176),e) && att::parsed(e.payload@,v)
    &&& path::certified(a,q::AWS@,v.certificate@,chain,now,key)
    &&& chain.len()>0 && chain[0]==q::AWS@
    &&& exists|ps:Seq<path::Profile>| ps.len()==chain.len()+1 &&
            key==path::point_bytes(v.certificate@,ps.last()) &&
            forall|i:int| 0<=i<chain.len() ==> #[trigger] signed_child(a,chain.push(v.certificate@),ps,i)
    &&& a.primitives.signature_valid(key,P::sha384(signed::message(e.protected@,e.payload@)),e.signature@)
}
pub proof fn approved_offer_chain<P:att::Primitives,N:Initiator>(a:&q::AtTime<P>,receipt:&q::Receipt,
    offer:Seq<u8>,pcrs:[[u8;48];3],deployment:[[u8;32];4])
    requires q::witness::<P,N>(a,receipt,offer,pcrs,deployment),
    ensures exists|e:cose::Envelope,v:doc::ParsedClaims,key:Seq<u8>|
        #[trigger] accepted_chain(a,offer,receipt.verification_time,e,v,key),
{
    signed::accepted_signature::<P,N>(a,receipt,offer,pcrs,deployment);
    let (e,v,key)=choose|e:cose::Envelope,v:doc::ParsedClaims,key:Seq<u8>|
        cose::original_fields(offer.skip(176),e) && att::parsed(e.payload@,v) &&
        path::certified(a,q::AWS@,v.certificate@,v.cabundle@.map(|_:int,b:&[u8]|b@),receipt.verification_time,key) &&
        e.signature@.len()==96 && signed::message(e.protected@,e.payload@)==doc::signing_bytes(e.protected@,e.payload@) &&
        a.primitives.signature_valid(key,P::sha384(signed::message(e.protected@,e.payload@)),e.signature@);
    certified_edges(a,q::AWS@,v.certificate@,v.cabundle@.map(|_:int,b:&[u8]|b@),receipt.verification_time,key);
    assert(accepted_chain(a,offer,receipt.verification_time,e,v,key));
}
}
