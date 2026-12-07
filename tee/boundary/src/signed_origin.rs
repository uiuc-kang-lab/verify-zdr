//! Relate the trusted production path to exact raw-message signing queries.
use vstd::prelude::*;
use crate::{attestation_acceptance as att,attestation_document as doc,attestation_parser as cose,
    attestation_path as path,nitro_client::{self,Authority,Initiator,Attested},client,policy,
    receipt_gate::{self,Epoch},signed_fields};
verus! {
pub open spec fn protected()->Seq<u8> {seq![0xa1u8,1u8,0x38u8,0x22u8]}
pub open spec fn tbs(payload:Seq<u8>)->Seq<u8> {doc::signing_bytes(protected(),payload)}
proof fn encoded_length(a:Seq<u8>)
    ensures tbs(a).len()==18+a.len()+if a.len()<24 {1int} else if a.len()<256 {2int} else {3int},
{
    assert(protected().len()==4);
    assert(doc::byte_header(4).len()==1);
    assert(seq![132u8,106u8,83u8,105u8,103u8,110u8,97u8,116u8,117u8,114u8,101u8,49u8].len()==12);
    if a.len()<24 {} else if a.len()<256 {} else {}
}
pub proof fn tbs_payload(a:Seq<u8>,b:Seq<u8>)
    requires tbs(a)==tbs(b),
    ensures a==b,
{
    let n=a.len();let m=b.len();encoded_length(a);encoded_length(b);
    if n<24 {if m<24 {} else if m<256 {} else {}}
    else if n<256 {if m<24 {} else if m<256 {} else {}}
    else {if m<24 {} else if m<256 {} else {}}
    assert(n==m);
    let s=tbs(a);let i=(s.len()-n) as int;
    assert(s.subrange(i,s.len() as int) =~= a);
    assert(s.subrange(i,s.len() as int) =~= b);
}
pub struct Signing {pub leaf:Seq<u8>,pub input:Seq<u8>,pub payload:Seq<u8>,pub epoch:nat}
pub open spec fn provisioned<A:Authority,N:Initiator>(r:Signing,epochs:Seq<Epoch>)->bool {
    &&& r.epoch<epochs.len()
    &&& r.input==tbs(r.payload)
    &&& exists|v:doc::ParsedClaims| att::parsed(r.payload,v)
        && epochs[r.epoch as int].measurement==A::sha256(att::measurement_bytes(v.pcrs))@
        && v.report_data==N::digest(receipt_gate::binding(|x| N::digest(x),
            epochs[r.epoch as int].challenge,epochs[r.epoch as int].key,epochs[r.epoch as int].deployment))
}
pub open spec fn signed_digest<A:Authority>(r:Signing,key:Seq<u8>,input:Seq<u8>)->bool {
    r.leaf==key && A::sha384(r.input)==A::sha384(input)
}
pub open spec fn incident<A:Authority,N:Initiator>(keys:Set<Seq<u8>>,log:Seq<Signing>,epochs:Seq<Epoch>,
    key:Seq<u8>,input:Seq<u8>)->bool {
    !keys.contains(key)
    || !(exists|i:int| 0<=i<log.len() && #[trigger] signed_digest::<A>(log[i],key,input))
    || (exists|i:int| 0<=i<log.len() && #[trigger] signed_digest::<A>(log[i],key,input) && log[i].input!=input)
    || (exists|i:int| 0<=i<log.len() && log[i].leaf==key && log[i].input==input && !provisioned::<A,N>(log[i],epochs))
}
pub open spec fn verified<A:Authority>(a:A,now:u64,bytes:Seq<u8>,c:client::Claims,
        e:cose::Envelope,v:doc::ParsedClaims,k:Seq<u8>)->bool {
    &&& cose::original_fields(bytes,e) && e.protected@==protected()
    &&& att::parsed(e.payload@,v) && att::fresh(v.timestamp,now)
    &&& path::certified(&a,A::trust_root(),v.certificate@,v.cabundle@.map(|i:int,b:&[u8]| b@),now,k)
    &&& a.signature_valid(k,A::sha384(tbs(e.payload@)),e.signature@)
    &&& c.measurement@==A::sha256(att::measurement_bytes(v.pcrs))@ && c.binding@==v.report_data@
}
proof fn resolve<A:Authority,N:Initiator>(a:client::Approval,keys:Set<Seq<u8>>,log:Seq<Signing>,epochs:Seq<Epoch>,
        key:Seq<u8>,payload:Seq<u8>,v:doc::ParsedClaims)
    requires att::parsed(payload,v),a.claims.measurement@==A::sha256(att::measurement_bytes(v.pcrs))@,
        a.claims.binding@==v.report_data@,!incident::<A,N>(keys,log,epochs,key,tbs(payload)),
    ensures !receipt_gate::unissued(|x| N::digest(x),epochs,a),
{
    let i=choose|i:int| 0<=i<log.len() && #[trigger] signed_digest::<A>(log[i],key,tbs(payload));
    let r=log[i];
    assert(r.input==tbs(payload));assert(provisioned::<A,N>(r,epochs));
    tbs_payload(r.payload,payload);
    let ep=epochs[r.epoch as int];
    let u=choose|u:doc::ParsedClaims| att::parsed(r.payload,u)
        && ep.measurement==A::sha256(att::measurement_bytes(u.pcrs))@
        && u.report_data==N::digest(receipt_gate::binding(|x| N::digest(x),ep.challenge,ep.key,ep.deployment));
    signed_fields::determinate(payload,u,v);
    assert(receipt_gate::issued(|x| N::digest(x),ep,a));
}
pub open spec fn provenance<A:Authority,N:Initiator>(ev:Seq<u8>,a:client::Approval,keys:Set<Seq<u8>>,
        log:Seq<Signing>,epochs:Seq<Epoch>)->bool {
    exists|authority:A,now:u64,e:cose::Envelope,v:doc::ParsedClaims,k:Seq<u8>|
        #[trigger] verified::<A>(authority,now,ev,a.claims,e,v,k)
        && (!receipt_gate::unissued(|x| N::digest(x),epochs,a) || incident::<A,N>(keys,log,epochs,k,tbs(e.payload@)))
}
pub proof fn authenticated_report<A:Authority,N:Initiator>(ev:Seq<u8>,a:client::Approval,
        keys:Set<Seq<u8>>,log:Seq<Signing>,epochs:Seq<Epoch>)
    requires nitro_client::authenticated::<A>(ev,a.claims),
    ensures provenance::<A,N>(ev,a,keys,log,epochs),
{
    let (authority,now,out)=choose|authority:A,now:u64,out:att::Accepted|
        #[trigger] att::authenticated(&authority,A::trust_root(),ev,now,&out) && nitro_client::maps(&out,a.claims);
    let (e,v,k)=choose|e:cose::Envelope,v:doc::ParsedClaims,k:Seq<u8>|
        cose::original_fields(ev,e) && att::parsed(e.payload@,v) && att::fresh(v.timestamp,now)
        && path::certified(&authority,A::trust_root(),v.certificate@,v.cabundle@.map(|i:int,b:&[u8]| b@),now,k)
        && authority.signature_valid(k,A::sha384(doc::signing_bytes(e.protected@,e.payload@)),e.signature@)
        && out.measurement()==A::sha256(att::measurement_bytes(v.pcrs)) && out.report_data()==v.report_data;
    assert(cose::original_fields(ev,e));
    assert(e.protected@==protected());
    assert(att::parsed(e.payload@,v));
    assert(att::fresh(v.timestamp,now));
    assert(path::certified(&authority,A::trust_root(),v.certificate@,v.cabundle@.map(|i:int,b:&[u8]| b@),now,k));
    assert(authority.signature_valid(k,A::sha384(tbs(e.payload@)),e.signature@));
    assert(a.claims.measurement@==A::sha256(att::measurement_bytes(v.pcrs))@);
    assert(a.claims.binding@==v.report_data@);
    assert(verified::<A>(authority,now,ev,a.claims,e,v,k));
    if !incident::<A,N>(keys,log,epochs,k,tbs(e.payload@)) {resolve::<A,N>(a,keys,log,epochs,k,e.payload@,v);}
}

pub proof fn accepted_report<A:Authority,N:Initiator>(expected:policy::Policy,encoded:Seq<u8>,nonce:&[u8;32],
        result:client::Accepted<N::Handshake>,first:Seq<u8>,keys:Set<Seq<u8>>,log:Seq<Signing>,epochs:Seq<Epoch>)
    requires client::accepted::<Attested<A,N>>(expected,encoded,nonce,result,first),
    ensures provenance::<A,N>(encoded.subrange(176,encoded.len() as int),result.approval(),keys,log,epochs),
{
    client::accepted_binding::<Attested<A,N>>(expected,encoded,nonce,result,first);
    authenticated_report::<A,N>(encoded.subrange(176,encoded.len() as int),result.approval(),keys,log,epochs);
}
/// Promote the exact report checked on this I/O path into the monitored receipt experiment.
pub fn monitored<I:crate::effects::Io,A:Authority,N:Initiator,D:crate::effects::Hash>(
    io:&mut I,p:&mut Attested<A,N>,expected:policy::Policy,nonce:&[u8;32],offer:&mut[u8],
    id:&[u8;8],body:&[u8],record:&mut[u8],out:&mut[u8],incoming:&mut[u8],plain:&mut[u8],
    Ghost(epochs):Ghost<Seq<Epoch>>,Ghost(keys):Ghost<Set<Seq<u8>>>,Ghost(log):Ghost<Seq<Signing>>)
    ->(m:Ghost<crate::receipt_attempts::Attempt<crate::effects::ClientTransport<Attested<A,N>>>>)
    ensures m@.valid::<D>(|x:Seq<u8>| N::digest(x)),
        match m@ {
            crate::receipt_attempts::Attempt::Stopped => m@.writes().len()==0,
            crate::receipt_attempts::Attempt::Established {report,context:c} => c.challenge==*nonce && c.log==epochs
                && report.after==final(io).observed()
                && exists|n:int| 176<=n<=final(offer)@.len()
                    && client::approval_matches::<Attested<A,N>>(expected,#[trigger] final(offer)@.take(n),nonce,c.approval)
                    && provenance::<A,N>(final(offer)@.subrange(176,n),c.approval,keys,log,epochs),
        },
{
    let m=crate::receipt_attempts::monitored::<I,A,N,D>(io,p,expected,nonce,offer,id,body,record,out,incoming,plain,Ghost(epochs));
    proof {
        if let crate::receipt_attempts::Attempt::Established {report:_,context:c}=m@ {
            let n=choose|n:int| 176<=n<=offer@.len()
                && client::approval_matches::<Attested<A,N>>(expected,#[trigger] offer@.take(n),nonce,c.approval)
                && nitro_client::authenticated::<A>(offer@.subrange(176,n),c.approval.claims);
            authenticated_report::<A,N>(offer@.subrange(176,n),c.approval,keys,log,epochs);
        }
    }
    m
}
}
