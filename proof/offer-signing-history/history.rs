use vstd::prelude::*;
use crate::{attestation_acceptance as att, attestation_document as doc, attestation_parser as cose,
    attestation_path as path, client_certificate_links as links, client_cose_signature as signed,
    nitro_client::Initiator, offer_qualification as q, preimage, signed_certificate_subject as subject};
verus! {

pub struct Check { pub key: Seq<u8>, pub message: Seq<u8>, pub signature: Seq<u8> }
pub struct Entry<K> { pub signer: K, pub message: Seq<u8> }

pub open spec fn checked<P:att::Primitives>(p:&P, c:Check)->bool {
    p.signature_valid(c.key, P::sha384(c.message), c.signature)
}

// The ledger contains every signing query available under the chosen key identity.
// Signatures on the same message may differ. Future queries do not count.
pub open spec fn recorded<K>(log:Seq<Entry<K>>, cut:int, id:spec_fn(Seq<u8>)->K, c:Check)->bool {
    exists|j:int| 0<=j<cut && #[trigger] log[j].signer==id(c.key) && log[j].message==c.message
}
pub open spec fn same_digest<K,P:att::Primitives>(log:Seq<Entry<K>>, cut:int, id:spec_fn(Seq<u8>)->K, c:Check, j:int)->bool {
    0<=j<cut && log[j].signer==id(c.key) && P::sha384(log[j].message)==P::sha384(c.message)
}
pub proof fn ledger_prefix<K,P:att::Primitives>(log:Seq<Entry<K>>, cut:int, id:spec_fn(Seq<u8>)->K, c:Check)
    requires 0<=cut<=log.len(),
    ensures recorded(log,cut,id,c)==recorded(log.take(cut),cut,id,c),
        forall|j:int| #[trigger] same_digest::<K,P>(log,cut,id,c,j)==
            (0<=j<cut && log.take(cut)[j].signer==id(c.key) && P::sha384(log.take(cut)[j].message)==P::sha384(c.message)),
        recorded(log,cut,id,c) == (exists|j:int| 0<=j<cut && #[trigger] log[j].message==c.message && log[j].signer==id(c.key)),
{
    assert forall|j:int| 0<=j<cut implies log.take(cut)[j]==log[j] by {}
}
pub open spec fn prefix_logged<K>(log:Seq<Entry<K>>, cut:int, id:spec_fn(Seq<u8>)->K, checks:Seq<Check>, n:int)->bool {
    forall|i:int| 0<=i<n ==> #[trigger] recorded(log,cut,id,checks[i])
}
pub open spec fn outcome<K,P:att::Primitives>(p:&P, log:Seq<Entry<K>>, cut:int, id:spec_fn(Seq<u8>)->K, checks:Seq<Check>)->bool {
    prefix_logged(log,cut,id,checks,checks.len() as int) || exists|i:int|
        0<=i<checks.len() && prefix_logged(log,cut,id,checks,i) && !recorded(log,cut,id,checks[i])
        && #[trigger] checked(p,checks[i]) && (
          (forall|j:int| !#[trigger] same_digest::<K,P>(log,cut,id,checks[i],j)) ||
          exists|j:int| #[trigger] same_digest::<K,P>(log,cut,id,checks[i],j) && log[j].message!=checks[i].message)
}
proof fn first_missing<K>(log:Seq<Entry<K>>,cut:int,id:spec_fn(Seq<u8>)->K,checks:Seq<Check>,n:int)
    requires 0<=n<=checks.len(), !prefix_logged(log,cut,id,checks,n),
    ensures exists|i:int| 0<=i<n && prefix_logged(log,cut,id,checks,i) && !#[trigger] recorded(log,cut,id,checks[i]),
    decreases n,
{
    if !prefix_logged(log,cut,id,checks,n-1) {first_missing(log,cut,id,checks,n-1);}
    else {
        let k=choose|k:int| 0<=k<n && !#[trigger] recorded(log,cut,id,checks[k]);
        assert(k==n-1);
    }
}
proof fn classify<K,P:att::Primitives>(p:&P,log:Seq<Entry<K>>,cut:int,id:spec_fn(Seq<u8>)->K,checks:Seq<Check>)
    requires 0<=cut<=log.len(), forall|i:int| 0<=i<checks.len() ==> #[trigger] checked(p,checks[i]),
    ensures outcome(p,log,cut,id,checks),
{
    let n=checks.len() as int;
    if !prefix_logged(log,cut,id,checks,n) {
        first_missing(log,cut,id,checks,n);
        let i=choose|i:int| 0<=i<n && prefix_logged(log,cut,id,checks,i) && !#[trigger] recorded(log,cut,id,checks[i]);
        if exists|j:int| #[trigger] same_digest::<K,P>(log,cut,id,checks[i],j) {
            let j=choose|j:int| #[trigger] same_digest::<K,P>(log,cut,id,checks[i],j);
            assert(log[j].message!=checks[i].message);
        }
        assert(checked(p,checks[i]));
    }
}

// Each check's successor is signed by the child key in the preceding certificate.
pub open spec fn monitored_prefix<K>(trusted:Set<K>, id:spec_fn(Seq<u8>)->K, checks:Seq<Check>, end:int)->bool {
    forall|k:int| 0<=k<=end ==> #[trigger] trusted.contains(id(checks[k].key))
}
pub open spec fn first_break<K,P:att::Primitives>(p:&P, trusted:Set<K>, log:Seq<Entry<K>>, cut:int, id:spec_fn(Seq<u8>)->K, checks:Seq<Check>, i:int)->bool {
    &&& 0<=i<checks.len() && prefix_logged(log,cut,id,checks,i) && monitored_prefix(trusted,id,checks,i)
    &&& checked(p,checks[i])
    &&& (!recorded(log,cut,id,checks[i]) && (
            (forall|j:int| !#[trigger] same_digest::<K,P>(log,cut,id,checks[i],j))
            || exists|j:int| #[trigger] same_digest::<K,P>(log,cut,id,checks[i],j) && log[j].message!=checks[i].message))
        || (i+1<checks.len() && recorded(log,cut,id,checks[i]) && !trusted.contains(id(checks[i+1].key)))
}
pub open spec fn anchored<K,P:att::Primitives>(p:&P, trusted:Set<K>, log:Seq<Entry<K>>, cut:int, id:spec_fn(Seq<u8>)->K, checks:Seq<Check>)->bool {
    (prefix_logged(log,cut,id,checks,checks.len() as int) && monitored_prefix(trusted,id,checks,checks.len() as int-1))
    || exists|i:int| #[trigger] first_break(p,trusted,log,cut,id,checks,i)
}
proof fn anchored_from<K,P:att::Primitives>(p:&P, trusted:Set<K>, log:Seq<Entry<K>>, cut:int, id:spec_fn(Seq<u8>)->K, checks:Seq<Check>, i:int)
    requires 0<=i<checks.len(), 0<=cut<=log.len(), prefix_logged(log,cut,id,checks,i),
        monitored_prefix(trusted,id,checks,i), forall|k:int| 0<=k<checks.len() ==> #[trigger] checked(p,checks[k]),
    ensures anchored(p,trusted,log,cut,id,checks),
    decreases checks.len() as int-i,
{
    assert(checked(p,checks[i]));
    if recorded(log,cut,id,checks[i]) {
        assert(prefix_logged(log,cut,id,checks,i+1));
        if i+1<checks.len() && trusted.contains(id(checks[i+1].key)) {
            assert(monitored_prefix(trusted,id,checks,i+1));
            anchored_from(p,trusted,log,cut,id,checks,i+1);
        }
    } else if exists|j:int| #[trigger] same_digest::<K,P>(log,cut,id,checks[i],j) {
        let j=choose|j:int| #[trigger] same_digest::<K,P>(log,cut,id,checks[i],j);
        assert(log[j].message!=checks[i].message);
    }
    if i+1<checks.len() && recorded(log,cut,id,checks[i]) && !trusted.contains(id(checks[i+1].key))
        || !recorded(log,cut,id,checks[i]) {
        assert(first_break(p,trusted,log,cut,id,checks,i));
    }
}
proof fn certificate_tag(bytes:Seq<u8>,profile:path::Profile)
    requires path::certificate_profile(bytes,profile),
    ensures path::tbs_bytes(bytes,profile).len()>0, path::tbs_bytes(bytes,profile)[0]==0x30u8,
{
    reveal(path::certificate_profile);
    assert(crate::attestation_der::certificate(bytes,profile.certificate));
}

pub open spec fn calls(certs:Seq<Seq<u8>>,ps:Seq<path::Profile>,e:cose::Envelope)->Seq<Check> {
    let last=certs.len() as int-1;
    Seq::new(last as nat, |i:int| Check{key:path::point_bytes(certs[i],ps[i]),
        message:path::tbs_bytes(certs[i+1],ps[i+1]),signature:ps[i+1].signature@})
        .push(Check{key:path::point_bytes(certs[last],ps[last]),message:signed::message(e.protected@,e.payload@),signature:e.signature@})
}
pub open spec fn offer_origin<K,P:att::Primitives,N:Initiator>(a:&q::AtTime<P>,r:&q::Receipt,wire:Seq<u8>,pcrs:[[u8;48];3],deployment:[[u8;32];4],
    trusted:Set<K>,log:Seq<Entry<K>>,cut:int,id:spec_fn(Seq<u8>)->K,e:cose::Envelope,v:doc::ParsedClaims,ps:Seq<path::Profile>)->bool {
    let chain=v.cabundle@.map(|_:int,b:&[u8]| b@);
    let certs=chain.push(v.certificate@);
    let checks=calls(certs,ps,e);
    &&& cose::original_fields(wire.skip(176),e) && att::parsed(e.payload@,v) && att::fresh(v.timestamp,r.verification_time)
    &&& v.report_data==N::digest(preimage::binding_input(&r.challenge,&r.responder_key,&N::digest(preimage::deployment_input(&deployment))))
    &&& P::sha256(att::measurement_bytes(v.pcrs))==P::sha256(att::measurement_bytes(pcrs))
    &&& chain.len()>0 && chain[0]==q::AWS@ && ps.len()==certs.len()
    &&& forall|i:int| 0<=i<certs.len() ==> path::certificate_profile(#[trigger] certs[i],ps[i])
    &&& path::certified(a,q::AWS@,v.certificate@,chain,r.verification_time,checks.last().key)
    &&& forall|i:int| 0<=i<chain.len() ==> #[trigger] links::signed_child(a,certs,ps,i)
    &&& 2<=checks.len()<=17 && checks.len()==certs.len()
    &&& forall|i:int| 0<=i<checks.len() ==> #[trigger] checked(&a.primitives,checks[i])
    &&& forall|i:int| 0<=i<chain.len() ==> #[trigger] subject::subject_key(checks[i].message)==checks[i+1].key
    &&& forall|i:int| 0<=i<chain.len() ==> #[trigger] checks[i].message.len()>0 && checks[i].message[0]==0x30u8
    &&& checks.last().message.len()>0 && checks.last().message[0]==0x84u8
    &&& outcome(&a.primitives,log,cut,id,checks)
    &&& trusted.contains(id(checks[0].key)) ==> anchored(&a.primitives,trusted,log,cut,id,checks)
}

pub proof fn approved_offer_origin<K,P:att::Primitives,N:Initiator>(a:&q::AtTime<P>,r:&q::Receipt,wire:Seq<u8>,pcrs:[[u8;48];3],deployment:[[u8;32];4],
    trusted:Set<K>,log:Seq<Entry<K>>,cut:int,id:spec_fn(Seq<u8>)->K)
    requires q::witness::<P,N>(a,r,wire,pcrs,deployment), 0<=cut<=log.len(),
    ensures exists|e:cose::Envelope,v:doc::ParsedClaims,ps:Seq<path::Profile>|
        #[trigger] offer_origin::<K,P,N>(a,r,wire,pcrs,deployment,trusted,log,cut,id,e,v,ps),
{
    let (e,v,key)=choose|e:cose::Envelope,v:doc::ParsedClaims,key:Seq<u8>|
        cose::original_fields(wire.skip(176),e) && att::parsed(e.payload@,v) && att::fresh(v.timestamp,r.verification_time)
        && (0<v.timestamp && r.verification_time as int*1000<=u64::MAX && v.timestamp as int<=r.verification_time as int*1000+30000 && r.verification_time as int*1000<=v.timestamp as int+300000)
        && v.cabundle@.len()>0 && v.cabundle@[0]@==q::AWS@
        && path::certified(a,q::AWS@,v.certificate@,v.cabundle@.map(|_:int,b:&[u8]| b@),r.verification_time,key)
        && crate::p384_signature::point_encoding(key) && crate::p384_signature::valid(e.signature@)
        && a.primitives.signature_valid(key,P::sha384(doc::signing_bytes(e.protected@,e.payload@)),e.signature@)
        && v.report_data==N::digest(preimage::binding_input(&r.challenge,&r.responder_key,&N::digest(preimage::deployment_input(&deployment))))
        && P::sha256(att::measurement_bytes(v.pcrs))==P::sha256(att::measurement_bytes(pcrs))
        && (v.pcrs==pcrs || att::measurement_bytes(v.pcrs)!=att::measurement_bytes(pcrs));
    let chain=v.cabundle@.map(|_:int,b:&[u8]| b@);
    let certs=chain.push(v.certificate@);
    let (ca,lp)=choose|ca:Seq<path::Profile>,lp:path::Profile|
        path::chain_profiles(a,q::AWS@,chain,r.verification_time,ca) && path::certificate_profile(v.certificate@,lp)
        && path::current(lp,r.verification_time) && path::leaf(lp)
        && path::link(a,chain.last(),ca.last(),v.certificate@,lp) && key==path::point_bytes(v.certificate@,lp);
    let ps=ca.push(lp);
    assert forall|i:int| 0<=i<certs.len() implies path::certificate_profile(#[trigger] certs[i],ps[i]) by {
        if i<chain.len() {assert(path::certificate_profile(chain[i],ca[i]));}
    }
    assert forall|i:int| 0<=i<chain.len() implies #[trigger] links::signed_child(a,certs,ps,i) by {
        if i+1<chain.len() {assert(path::link(a,chain[i],ca[i],chain[i+1],ca[i+1]));}
        else {assert(i==chain.len() as int-1);}
    }
    signed::canonical(e.protected@,e.payload@);
    let checks=calls(certs,ps,e);
    assert(checks.last().key==key);
    assert forall|i:int| 0<=i<checks.len() implies #[trigger] checked(&a.primitives,checks[i]) by {
        if i<chain.len() {assert(links::signed_child(a,certs,ps,i));}
        else {assert(i==chain.len());}
    }
    assert forall|i:int| 0<=i<chain.len() implies #[trigger] checks[i].message.len()>0 && checks[i].message[0]==0x30u8 by {
        certificate_tag(certs[i+1],ps[i+1]);
    }
    assert forall|i:int| 0<=i<chain.len() implies #[trigger] subject::subject_key(checks[i].message)==checks[i+1].key by {
        subject::signed_subject(certs[i+1],ps[i+1]);
    }
    if trusted.contains(id(checks[0].key)) {
        assert(monitored_prefix(trusted,id,checks,0));
        anchored_from(&a.primitives,trusted,log,cut,id,checks,0);
    }
    classify(&a.primitives,log,cut,id,checks);
    assert(offer_origin::<K,P,N>(a,r,wire,pcrs,deployment,trusted,log,cut,id,e,v,ps));
}

// Specialize the honest-signer correspondence and enrollment policy just on
// checks reached by this offer. One correspondence event can cover many checks.
pub proof fn path_from_issuance<K,P:att::Primitives,N:Initiator>(a:&q::AtTime<P>,r:&q::Receipt,wire:Seq<u8>,
    pcrs:[[u8;48];3],deployment:[[u8;32];4],trusted:Set<K>,log:Seq<Entry<K>>,cut:int,
    id:spec_fn(Seq<u8>)->K,e:cose::Envelope,v:doc::ParsedClaims,ps:Seq<path::Profile>,checks:Seq<Check>)
    requires
        offer_origin::<K,P,N>(a,r,wire,pcrs,deployment,trusted,log,cut,id,e,v,ps),
        checks==calls(v.cabundle@.map(|_:int,b:&[u8]| b@).push(v.certificate@),ps,e),
        trusted.contains(id(checks[0].key)),
        // An honest verification accepts only a message previously signed by that key.
        forall|i:int| 0<=i<checks.len() && trusted.contains(id(checks[i].key)) && #[trigger] checked(&a.primitives,checks[i])
            ==> recorded(log,cut,id,checks[i]),
        // Every authenticated delegation along this path enrolls the subject of its signed bytes.
        forall|i:int| 0<=i<checks.len()-1 && trusted.contains(id(checks[i].key)) && #[trigger] recorded(log,cut,id,checks[i])
            ==> trusted.contains(id(subject::subject_key(checks[i].message))),
    ensures prefix_logged(log,cut,id,checks,checks.len() as int), monitored_prefix(trusted,id,checks,checks.len() as int-1),
{
    assert(anchored(&a.primitives,trusted,log,cut,id,checks));
    if !prefix_logged(log,cut,id,checks,checks.len() as int) || !monitored_prefix(trusted,id,checks,checks.len() as int-1) {
        let i=choose|i:int| #[trigger] first_break(&a.primitives,trusted,log,cut,id,checks,i);
        assert(trusted.contains(id(checks[i].key)));
        assert(recorded(log,cut,id,checks[i]));
        assert(subject::subject_key(checks[i].message)==checks[i+1].key);
        assert(false);
    }
}
}
