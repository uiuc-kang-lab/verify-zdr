// Public evidence recovered from the original successful client approval.
use alloc::vec::Vec;
use vstd::prelude::*;
use crate::{attestation_acceptance as att,attestation_der as der,attestation_document as doc,
    attestation_parser as cose,attestation_path as path,binding_monitor as mon,client,
    nitro_client::{Attested,Authority,Initiator},offer,preimage,receipt_gate,setup,signed_fields,signed_origin as origin};

verus! {

pub struct Report {
    pub nonce:[u8;32], pub preimage:[u8;161], pub digest:[u8;32],
    pub key:Vec<u8>,pub message:Vec<u8>, pub signature:Vec<u8>,
}
impl Report{
    pub open spec fn raw(&self)->mon::Raw {mon::Raw{leaf:self.key@,input:self.message@,signature:self.signature@}}
    #[verifier::opaque]
    pub open spec fn sound<A:Authority,N:Initiator>(&self,t:setup::Trial)->bool{
        let a=t.approval.unwrap().0;
        &&& t.approval is Some && setup::valid::<A,N>(t)
        &&& self.nonce==t.nonce && self.raw()==t.approval.unwrap().1.raw
        &&& self.preimage@==preimage::binding_input(&self.nonce,&a.key,&N::digest(preimage::deployment_input(&a.deployment)))
        &&& self.digest==N::digest(self.preimage@) && self.digest==a.claims.binding
        &&& self.signature.len()==96 && self.message.len()<=cose::MAX_DOCUMENT+21
    }
}

proof fn envelope(bytes:Seq<u8>,a:cose::Envelope,b:cose::Envelope)
    requires cose::original_fields(bytes,a),cose::original_fields(bytes,b),
    ensures a.protected@==b.protected@,a.payload@==b.payload@,a.signature@==b.signature@,
{
    let x=a.layout@;let y=b.layout@;
    assert(x.array==y.array);
    assert(x.protected_head==y.protected_head);
    assert(x.protected_start==y.protected_start);
    assert(x.payload_head==y.payload_head);
    assert(x.payload_start==y.payload_start && x.signature_head==y.signature_head);
}

proof fn verification<'a,A:Authority,N:Initiator>(t:setup::Trial)->(r:(A,u64,cose::Envelope<'a>,doc::ParsedClaims<'a>))
    requires setup::valid::<A,N>(t),t.approval is Some,
    ensures ({
        let (a,au)=t.approval.unwrap();let (v,now,e,c)=r;
        &&& origin::verified::<A>(v,now,au.bytes,a.claims,e,c,au.raw.leaf)
        &&& origin::tbs(e.payload@)==au.raw.input && e.signature@==au.raw.signature
    }),
{
    let (a,au)=t.approval.unwrap();
    choose|v:A,now:u64,e:cose::Envelope,c:doc::ParsedClaims|
        #[trigger]origin::verified::<A>(v,now,au.bytes,a.claims,e,c,au.raw.leaf)
        && origin::tbs(e.payload@)==au.raw.input && e.signature@==au.raw.signature
}

pub proof fn common_statement<A:Authority,N:Initiator>(a:Report,b:Report,x:setup::Trial,y:setup::Trial)
    requires a.sound::<A,N>(x),b.sound::<A,N>(y),a.message@==b.message@,
    ensures a.digest==b.digest,
{
    reveal(Report::sound);
    let (_,_,ea,ca)=verification::<A,N>(x);let (_,_,eb,cb)=verification::<A,N>(y);
    origin::tbs_payload(ea.payload@,eb.payload@);
    signed_fields::determinate(ea.payload@,ca,cb);
}

pub proof fn challenge_slice<N:Initiator>(r:Report,t:setup::Trial)
    requires t.approval is Some,r.nonce==t.nonce,
        r.preimage@==preimage::binding_input(&r.nonce,&t.approval.unwrap().0.key,
             &N::digest(preimage::deployment_input(&t.approval.unwrap().0.deployment))),
    ensures r.preimage@.subrange(65,97)==r.nonce@,
{let a=t.approval.unwrap().0;receipt_gate::binding_fields(r.nonce,a.key,N::digest(preimage::deployment_input(&a.deployment)));}

// Decode only the original signed subjectPublicKey point. Certificate validity,
// clock, and authority belong to the completed approval. No second signature
// verification or current-time lookup is used by this postprocessor.
fn leaf<'a>(raw:&'a[u8],Ghost(p):Ghost<path::Profile>)->(out:&'a[u8])
    requires path::certificate_profile(raw@,p),
    ensures out@==path::point_bytes(raw@,p),
{
    proof{reveal(path::certificate_profile);}
    let c=der::decode(raw).unwrap();assert(c==p.certificate);
    let f=der::read_fields(raw,&c).unwrap();assert(f==p.fields);
    let ghost a=choose|a:der::Tlv| der::tlv(raw@,f.spki.content as int,48,a)
        && der::tlv(raw@,a.end as int,3,p.point) && p.point.end==f.spki.end
        && p.point.content<p.point.end && raw@[p.point.content as int]==0;
    let alg=der::read(raw,f.spki.content,48).unwrap();assert(alg==a);
    let point=der::read(raw,alg.end,3).unwrap();assert(point==p.point);
    &raw[point.content+1..point.end]
}

// Independent archive fixtures can use the same public point extractor after
// the original DER profile parser has supplied its shape witness.
pub fn certificate_point(raw:&[u8])->(out:Option<&[u8]>)
    ensures out is Some ==> exists|p:path::Profile| path::certificate_profile(raw@,p)
        && out.unwrap()@==path::point_bytes(raw@,p),
{
    let p=match path::profile(raw){Some(p)=>p,None=>return None};
    Some(leaf(raw,Ghost(p)))
}

pub proof fn distinct_inputs<A:Authority,N:Initiator>(a:Report,b:Report,x:setup::Trial,y:setup::Trial)
    requires a.sound::<A,N>(x),b.sound::<A,N>(y),a.nonce!=b.nonce,a.digest==b.digest,
    ensures a.preimage@!=b.preimage@,N::digest(a.preimage@)==N::digest(b.preimage@),
{
    reveal(Report::sound);
    challenge_slice::<N>(a,x);challenge_slice::<N>(b,y);
    if a.preimage@==b.preimage@{assert(a.nonce =~= b.nonce);}
}

pub fn extract<A:Authority,N:Initiator>(wire:&[u8],nonce:&[u8;32],
    Ghost(t):Ghost<setup::Trial>,Ghost(policy):Ghost<crate::policy::Policy>)->(r:Report)
    requires setup::valid::<A,N>(t),t.approval is Some,t.offer==wire@,t.nonce==*nonce,
        client::approval_matches::<Attested<A,N>>(policy,t.offer,nonce,t.approval.unwrap().0),
    ensures r.sound::<A,N>(t),r.nonce==*nonce,
{
    proof{reveal(Report::sound);}
    let ghost (a,au)=t.approval.unwrap();
    let ghost witness=verification::<A,N>(t);
    let o=offer::decode(wire).unwrap();
    proof{assert(o.key =~= a.key); assert(o.deployment =~= a.deployment) by {
        assert forall|j:int|0<=j<4 implies o.deployment@[j] == a.deployment@[j] by {
            assert(j==0 || j==1 || j==2 || j==3);assert(o.deployment@[j] =~= a.deployment@[j]);
        }
    }}
    let dep=N::sha256(&preimage::deployment(&o.deployment));
    let pre=preimage::binding(nonce,&o.key,&dep);let digest=N::sha256(&pre);
    proof{assert(exists|l:cose::Layout|cose::valid_layout(o.evidence@,l)) by {
        let l=witness.2.layout@;assert(cose::valid_layout(o.evidence@,l));}}
    let e=cose::decode(o.evidence).unwrap();proof{envelope(o.evidence@,witness.2,e);}
    let ghost v=witness.3;
    proof{
        let (d,c)=choose|d:doc::Document,c:doc::Claims| doc::document(e.payload@,d.first as int,d.entries@)
            && c.valid(e.payload@) && doc::claims_match(d.entries@,c) && doc::materialized(e.payload@,c,v);
        assert(exists|first:int,es:Seq<doc::Entry>|doc::document(e.payload@,first,es));
    }
    let fields=doc::parse(e.payload).unwrap();
    proof{signed_fields::determinate(e.payload@,fields,v);}
    let ghost chain=v.cabundle@.map(|_,b:&[u8]|b@);
    let ghost (ps,lp)=choose|ps:Seq<path::Profile>,lp:path::Profile|
        path::chain_profiles(&witness.0,A::trust_root(),chain,witness.1,ps)
        && path::certificate_profile(v.certificate@,lp) && path::current(lp,witness.1) && path::leaf(lp)
        && #[trigger] path::link(&witness.0,chain.last(),ps.last(),v.certificate@,lp)
        && au.raw.leaf==path::point_bytes(v.certificate@,lp);
    let mut key=Vec::new();key.extend_from_slice(leaf(fields.certificate,Ghost(lp)));
    let mut signature=Vec::new();signature.extend_from_slice(e.signature);
    let message=doc::signature_structure(e.protected,e.payload).unwrap();
    proof{
        assert(key@==au.raw.leaf);
        assert(message@==au.raw.input);
        assert(signature@==au.raw.signature);
        assert(pre@==preimage::binding_input(nonce,&a.key,&N::digest(preimage::deployment_input(&a.deployment))));
        assert(digest =~= a.claims.binding);
        assert(signature.len()==96);
        assert(message.len()<=cose::MAX_DOCUMENT+21);
    }
    Report{nonce:*nonce,preimage:pre,digest,key,message,signature}
}
}
