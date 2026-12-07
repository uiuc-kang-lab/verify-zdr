//! The exact public verification or collision query for a monitored unauthorized receipt.
use vstd::prelude::*;
use crate::{attestation_acceptance as att,attestation_document as doc,attestation_parser as cose,
    client,effects::{self,Hash},nitro_client::{Authority,Initiator,Attested},policy,preimage,
    receipt_attempts::{ApprovalRecord,Attempt},receipt_gate::{self as gate,Epoch},
    signed_fields,signed_origin::{self as origin,Signing}};
verus! {
pub struct Raw {pub leaf:Seq<u8>,pub input:Seq<u8>,pub signature:Seq<u8>}
pub struct Archive {pub leaves:Set<Seq<u8>>,pub signs:Seq<Signing>}
pub struct Audit {pub bytes:Seq<u8>,pub raw:Raw,pub archive:Archive}
pub open spec fn from_client<A:Authority>(ev:Seq<u8>,a:client::Approval,raw:Raw)->bool {
    exists|auth:A,now:u64,e:cose::Envelope,v:doc::ParsedClaims|
        #[trigger] origin::verified::<A>(auth,now,ev,a.claims,e,v,raw.leaf)
        && origin::tbs(e.payload@)==raw.input && e.signature@==raw.signature
}
pub open spec fn checked<A:Authority,N:Initiator>(c:ApprovalRecord,t:Audit)->bool {
    from_client::<A>(t.bytes,c.approval,t.raw)
    && c.approval.claims.binding@==N::digest(gate::binding(|x| N::digest(x),c.challenge,c.approval.key,c.approval.deployment))@
}
pub open spec fn prior(a:Archive,raw:Raw)->bool {
    exists|i:int| 0<=i<a.signs.len() && a.signs[i].leaf==raw.leaf && a.signs[i].input==raw.input
}
pub open spec fn matches(r:Signing,raw:Raw)->bool {r.leaf==raw.leaf && r.input==raw.input}
pub enum Query {Verify(Raw),Compare(Seq<u8>,Seq<u8>)}
pub enum Reason {Owned,Uncovered,Provisioning(nat),KeyReuse,Game(Query)}
pub open spec fn wins<A:Authority,N:Initiator>(a:Archive,q:Query)->bool {
    match q {
        Query::Verify(raw)=>a.leaves.contains(raw.leaf) && !prior(a,raw)
            && exists|auth:A| auth.signature_valid(raw.leaf,A::sha384(raw.input),raw.signature),
        Query::Compare(x,y)=>x!=y && N::digest(x)@==N::digest(y)@,
    }
}
pub open spec fn select<A:Authority,N:Initiator>(c:ApprovalRecord,t:Audit)->Reason {
    let a=c.approval;let arc=t.archive;let raw=t.raw;let digest=|x| N::digest(x);
    if !arc.leaves.contains(raw.leaf) {Reason::Uncovered}
    else if !prior(arc,raw) {Reason::Game(Query::Verify(raw))}
    else {
        let i=choose|i:int| 0<=i<arc.signs.len() && arc.signs[i].leaf==raw.leaf && arc.signs[i].input==raw.input;
        let r=arc.signs[i];
        if !origin::provisioned::<A,N>(r,c.log) {Reason::Provisioning(i as nat)}
        else {
            let e=c.log[r.epoch as int];
            let x=gate::binding(digest,c.challenge,a.key,a.deployment);
            let y=gate::binding(digest,e.challenge,e.key,e.deployment);
            let u=preimage::deployment_input(&a.deployment);let v=preimage::deployment_input(&e.deployment);
            if x!=y {Reason::Game(Query::Compare(x,y))}
            else if u!=v {Reason::Game(Query::Compare(u,v))}
            else if gate::reused_key(c.log,c.challenge,a) {Reason::KeyReuse} else {Reason::Owned}
        }
    }
}
pub open spec fn valid<A:Authority,N:Initiator>(reason:Reason,c:ApprovalRecord,t:Audit)->bool {
    match reason {
        Reason::Owned=>gate::good_owner(c.log,c.challenge,c.approval),
        Reason::Uncovered=>!t.archive.leaves.contains(t.raw.leaf),
        Reason::Provisioning(i)=>i<t.archive.signs.len() && matches(t.archive.signs[i as int],t.raw)
            && !origin::provisioned::<A,N>(t.archive.signs[i as int],c.log),
        Reason::KeyReuse=>gate::reused_key(c.log,c.challenge,c.approval),
        Reason::Game(q)=>wins::<A,N>(t.archive,q) && match q {
            Query::Verify(raw)=>raw==t.raw,
            Query::Compare(x,y)=>(x.len()==161 && y.len()==161)||(x.len()==159 && y.len()==159),
        },
    }
}
pub proof fn classify<A:Authority,N:Initiator>(c:ApprovalRecord,t:Audit)
    requires checked::<A,N>(c,t),
    ensures valid::<A,N>(select::<A,N>(c,t),c,t),
{
    let a=c.approval;let arc=t.archive;let raw=t.raw;let digest=|x| N::digest(x);
    let (auth,now,e,v)=choose|auth:A,now:u64,e:cose::Envelope,v:doc::ParsedClaims|
        #[trigger] origin::verified::<A>(auth,now,t.bytes,a.claims,e,v,raw.leaf)
        && origin::tbs(e.payload@)==raw.input && e.signature@==raw.signature;
    if !arc.leaves.contains(raw.leaf) {return;}
    if !prior(arc,raw) {
        assert(auth.signature_valid(raw.leaf,A::sha384(raw.input),raw.signature));
        assert(wins::<A,N>(arc,Query::Verify(raw)));return;
    }
    let i=choose|i:int| 0<=i<arc.signs.len() && arc.signs[i].leaf==raw.leaf && arc.signs[i].input==raw.input;
    let r=arc.signs[i];if !origin::provisioned::<A,N>(r,c.log) {return;}
    let ep=c.log[r.epoch as int];origin::tbs_payload(r.payload,e.payload@);
    let u=choose|u:doc::ParsedClaims| att::parsed(r.payload,u)
        && ep.measurement==A::sha256(att::measurement_bytes(u.pcrs))@
        && u.report_data==N::digest(gate::binding(|x| N::digest(x),ep.challenge,ep.key,ep.deployment));
    signed_fields::determinate(r.payload,u,v);
    let x=gate::binding(digest,c.challenge,a.key,a.deployment);let y=gate::binding(digest,ep.challenge,ep.key,ep.deployment);
    let f=preimage::deployment_input(&a.deployment);let g=preimage::deployment_input(&ep.deployment);
    gate::binding_fields(c.challenge,a.key,N::digest(f));gate::binding_fields(ep.challenge,ep.key,N::digest(g));
    gate::deployment_fields(a.deployment);gate::deployment_fields(ep.deployment);
    assert(x.len()==161 && y.len()==161);assert(f.len()==159 && g.len()==159);
    if x!=y {assert(wins::<A,N>(arc,Query::Compare(x,y)));return;}
    assert(N::digest(f)@==N::digest(g)@);
    if f!=g {assert(wins::<A,N>(arc,Query::Compare(f,g)));return;}
    assert forall|j:int| 0<=j<4 implies a.deployment@[j]@==ep.deployment@[j]@ by {
        assert(f.subrange(31+j*32,63+j*32)==a.deployment@[j]@);
    }
    assert(gate::owner(ep,c.challenge,a));
    if !gate::reused_key(c.log,c.challenge,a) {
        assert forall|j:int| 0<=j<c.log.len() && #[trigger] c.log[j].key@==a.key@ implies j==r.epoch by {
            if j!=r.epoch {assert(gate::reused_key(c.log,c.challenge,a));}
        }
        assert(gate::good_owner(c.log,c.challenge,a));
    }
}
pub struct Observed<T:crate::composition::Transport> {pub attempt:Attempt<T>,pub audit:Option<Audit>}
pub open spec fn attested<A:Authority,N:Initiator,T:crate::composition::Transport>(x:Observed<T>)->bool {
    match x.attempt {
        Attempt::Stopped=>x.audit is None,
        Attempt::Established {report:_,context:c}=>x.audit is Some && checked::<A,N>(c,x.audit.unwrap()),
    }
}
proof fn extract<A:Authority,N:Initiator>(ev:Seq<u8>,a:client::Approval,archive:Archive,epochs:Seq<Epoch>)->(r:Raw)
    requires origin::provenance::<A,N>(ev,a,archive.leaves,archive.signs,epochs),
    ensures from_client::<A>(ev,a,r),
{
    assert(exists|auth:A,now:u64,e:cose::Envelope,v:doc::ParsedClaims,k:Seq<u8>|
        #[trigger] origin::verified::<A>(auth,now,ev,a.claims,e,v,k));
    let (auth,now,e,v,k)=choose|auth:A,now:u64,e:cose::Envelope,v:doc::ParsedClaims,k:Seq<u8>|
        #[trigger] origin::verified::<A>(auth,now,ev,a.claims,e,v,k);
    let raw=Raw {leaf:k,input:origin::tbs(e.payload@),signature:e.signature@};
    assert(origin::verified::<A>(auth,now,ev,a.claims,e,v,raw.leaf)
        && origin::tbs(e.payload@)==raw.input && e.signature@==raw.signature);
    assert(from_client::<A>(ev,a,raw));
    raw
}
/// The exact signed input and signature are taken from the offer bytes used by this I/O.
pub fn monitored<I:effects::Io,A:Authority,N:Initiator,D:Hash>(
    io:&mut I,p:&mut Attested<A,N>,expected:policy::Policy,nonce:&[u8;32],offer:&mut[u8],
    id:&[u8;8],body:&[u8],record:&mut[u8],out:&mut[u8],incoming:&mut[u8],plain:&mut[u8],
    Ghost(epochs):Ghost<Seq<Epoch>>,Ghost(archive):Ghost<Archive>)
    ->(r:Ghost<Observed<effects::ClientTransport<Attested<A,N>>>>)
    ensures attested::<A,N,_>(r@),r@.attempt.valid::<D>(|x:Seq<u8>| N::digest(x)),
        match r@.attempt {
            Attempt::Stopped=>r@.attempt.writes().len()==0,
            Attempt::Established {report,context:c}=>c.challenge==*nonce && c.log==epochs
             && report.after==final(io).observed() && r@.audit.unwrap().archive==archive
             && exists|n:int| 176<=n<=final(offer)@.len()
                && client::approval_matches::<Attested<A,N>>(expected,#[trigger] final(offer)@.take(n),nonce,c.approval)
                && r@.audit.unwrap().bytes==final(offer)@.subrange(176,n),
        },
{
    let m=origin::monitored::<I,A,N,D>(io,p,expected,nonce,offer,id,body,record,out,incoming,plain,
        Ghost(epochs),Ghost(archive.leaves),Ghost(archive.signs));
    let ghost audit;
    proof {audit=match m@ {
        Attempt::Stopped=>None,
        Attempt::Established {report:_,context:c}=>{
            let n=choose|n:int| 176<=n<=offer@.len()
                && client::approval_matches::<Attested<A,N>>(expected,#[trigger] offer@.take(n),nonce,c.approval)
                && origin::provenance::<A,N>(offer@.subrange(176,n),c.approval,archive.leaves,archive.signs,epochs);
            let ev=offer@.subrange(176,n);
            let raw=extract::<A,N>(ev,c.approval,archive,epochs);
            assert(c.approval.claims.binding@==N::digest(gate::binding(|b| N::digest(b),c.challenge,c.approval.key,c.approval.deployment))@);
            Some(Audit {bytes:ev,raw,archive})
        },
    };}
    Ghost(Observed {attempt:m@,audit})
}
}
