// Included in public_nitro_structure alongside the unique public chain decoder.
use crate::attestation_der as der;
verus! {
pub open spec fn encoded_names(b:Seq<u8>,issuer:Seq<u8>,subject:Seq<u8>)->bool {
    exists|c:der::Certificate,f:der::Fields| #[trigger] der::fields(b,c,f)
        && f.issuer.content<f.issuer.end && f.subject.content<f.subject.end
        && issuer==b.subrange(f.issuer.start as int,f.issuer.end as int)
        && subject==b.subrange(f.subject.start as int,f.subject.end as int)
}

fn names(b:&[u8])->(out:Option<(&[u8],&[u8])>)
    ensures out matches Some((i,s)) ==> encoded_names(b@,i@,s@),
        forall|i:Seq<u8>,s:Seq<u8>| #[trigger] encoded_names(b@,i,s) ==>
            (out matches Some((issuer,subject)) && issuer@==i && subject@==s),
{
    let c=match der::decode(b) {Some(c)=>c,None=>{
        assert forall|c:der::Certificate,f:der::Fields| !#[trigger] der::fields(b@,c,f) by {
            if der::fields(b@,c,f) {assert(der::certificate(b@,c));}
        }
        return None
    }};
    let f=match der::read_fields(b,&c) {Some(f)=>f,None=>return None};
    if f.issuer.content==f.issuer.end || f.subject.content==f.subject.end {return None;}
    let issuer=&b[f.issuer.start..f.issuer.end];
    let subject=&b[f.subject.start..f.subject.end];
    assert(encoded_names(b@,issuer@,subject@));
    Some((issuer,subject))
}

#[verifier::opaque]
pub open spec fn name_edge(parent:Seq<u8>,child:Seq<u8>)->bool {
    exists|pi:Seq<u8>,common:Seq<u8>,cs:Seq<u8>| #[trigger] encoded_names(parent,pi,common)
        && #[trigger] encoded_names(child,common,cs)
}
fn names_match(parent:&[u8],child:&[u8])->(ok:bool)
    ensures ok==name_edge(parent@,child@),
{
    reveal(name_edge);
    let (pi,subject)=match names(parent) {Some(pair)=>pair,None=>return false};
    let (issuer,cs)=match names(child) {Some(pair)=>pair,None=>return false};
    let ok=doc::equal(subject,issuer);
    if ok {assert(encoded_names(parent@,pi@,issuer@) && encoded_names(child@,issuer@,cs@));}
    ok
}

pub open spec fn route(x:PathInputs)->bool {
    &&& 0<x.2.len()
    &&& forall|i:int| 1<=i<x.2.len() ==> name_edge(x.2[i-1],#[trigger] x.2[i])
    &&& name_edge(x.2.last(),x.1)
}
pub open spec fn possible_names(bytes:Seq<u8>)->bool {
    exists|x:PathInputs| #[trigger] encoded_path(bytes,x) && route(x)
}
fn route_matches(v:&doc::ParsedClaims)->(ok:bool)
    ensures ok==route(doc::path_input(*v)),
{
    let ghost x=doc::path_input(*v);
    if v.cabundle.len()==0 {return false;}
    let mut i=1usize;
    while i<v.cabundle.len()
        invariant 1<=i<=v.cabundle@.len(),x==doc::path_input(*v),
            forall|j:int| 1<=j<i ==> name_edge(x.2[j-1],#[trigger] x.2[j]),
        decreases v.cabundle.len()-i,
    {
        assert(x.2[i as int]==v.cabundle@[i as int]@ && x.2[i as int-1]==v.cabundle@[i as int-1]@);
        if !names_match(v.cabundle[i-1],v.cabundle[i]) {return false;}
        i+=1;
    }
    assert(x.2.last()==v.cabundle@[i as int-1]@);
    let ok=names_match(v.cabundle[i-1],v.certificate);
    ok
}
pub fn chain_names_possible(bytes:&[u8])->(ok:bool)
    ensures ok==possible_names(bytes@),
{
    let v=match public_chain(bytes) {Some(v)=>v,None=>return false};
    let ok=route_matches(&v);
    if ok {assert(route(doc::path_input(v))); assert(encoded_path(bytes@,doc::path_input(v)));}
    ok
}

proof fn verified_name_edge<P:cert::Primitives>(p:&P,b:Seq<u8>,parent:cert::Profile,d:Seq<u8>,child:cert::Profile)
    requires cert::certificate_profile(b,parent),cert::certificate_profile(d,child),cert::link(p,b,parent,d,child),
    ensures name_edge(b,d),
{
    reveal(cert::certificate_profile); reveal(name_edge);
    let pi=b.subrange(parent.fields.issuer.start as int,parent.fields.issuer.end as int);
    let common=b.subrange(parent.fields.subject.start as int,parent.fields.subject.end as int);
    let cs=d.subrange(child.fields.subject.start as int,child.fields.subject.end as int);
    assert(encoded_names(b,pi,common) && encoded_names(d,common,cs));
}

pub proof fn authenticated_names<A:nitro::Authority>(bytes:Seq<u8>,c:client::Claims)
    requires nitro::authenticated::<A>(bytes,c),
    ensures possible_names(bytes),
{
    let (a,t,out)=choose|a:A,t:u64,out:att::Accepted|
        #[trigger] att::authenticated(&a,A::trust_root(),bytes,t,&out) && nitro::maps(&out,c);
    let (e,v,k)=choose|e:cose::Envelope,v:doc::ParsedClaims,k:Seq<u8>|
        #[trigger] cose::original_fields(bytes,e) && #[trigger] att::parsed(e.payload@,v)
        && #[trigger] sig::point_encoding(k)
        && cert::certified(&a,A::trust_root(),v.certificate@,v.cabundle@.map(|i:int,b:&[u8]| b@),t,k);
    let x=doc::path_input(v);
    assert(v.cabundle@.map(|i:int,b:&[u8]| b@) =~= x.2);
    let (ps,lp)=choose|ps:Seq<cert::Profile>,lp:cert::Profile|
        #[trigger] cert::chain_profiles(&a,A::trust_root(),x.2,t,ps)
        && #[trigger] cert::certificate_profile(x.1,lp) && cert::link(&a,x.2.last(),ps.last(),x.1,lp);
    assert forall|i:int| 1<=i<x.2.len() implies name_edge(x.2[i-1],#[trigger] x.2[i]) by {
        verified_name_edge(&a,x.2[i-1],ps[i-1],x.2[i],ps[i]);
    }
    assert(cert::certificate_profile(x.2[x.2.len()-1],ps[x.2.len()-1]));
    verified_name_edge(&a,x.2.last(),ps.last(),x.1,lp);
    assert(route(x) && encoded_path(bytes,x));
}
}
