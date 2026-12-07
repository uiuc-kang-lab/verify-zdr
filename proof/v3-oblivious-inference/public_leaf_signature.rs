// The public certificate bytes determine the exact key used on the COSE Sig_structure.
verus! {
pub open spec fn has_key(bytes:Seq<u8>)->bool {exists|k:Seq<u8>| cert::encoded_key(bytes,k)}
pub open spec fn path_keys(x:PathInputs,k:Seq<u8>)->bool {
    cert::encoded_key(x.1,k) && forall|i:int| 0<=i<x.2.len() ==> has_key(#[trigger] x.2[i])
}
pub open spec fn signing_key(bytes:Seq<u8>,k:Seq<u8>)->bool {
    exists|x:PathInputs| #[trigger] encoded_path(bytes,x) && path_keys(x,k)
}
pub fn public_signer(bytes:&[u8])->(out:Option<&[u8]>)
    ensures out matches Some(k) ==> signing_key(bytes@,k@),
        forall|k:Seq<u8>| #[trigger] signing_key(bytes@,k) ==> (out matches Some(s) && s@==k),
{
    let v=match public_chain(bytes) {Some(v)=>v,None=>return None};
    let ghost x=doc::path_input(v);
    let mut i=0usize;
    while i<v.cabundle.len()
        invariant i<=v.cabundle@.len(),x==doc::path_input(v),encoded_path(bytes@,x),
            forall|z:PathInputs| #[trigger] encoded_path(bytes@,z) ==> z==x,
            forall|j:int| 0<=j<i ==> has_key(#[trigger] x.2[j]),
        decreases v.cabundle.len()-i,
    {
        assert(x.2[i as int]==v.cabundle@[i as int]@);
        let key=match cert::public_key(v.cabundle[i]) {Some(k)=>k,None=>return None};
        assert(cert::encoded_key(x.2[i as int],key@));
        assert(has_key(x.2[i as int]));
        i+=1;
    }
    let key=cert::public_key(v.certificate);
    if let Some(k)=key {assert(path_keys(x,k@));}
    key
}

pub proof fn certified_signer<P:att::Primitives>(p:&P,root:Seq<u8>,b:Seq<u8>,t:u64,out:&att::Accepted)
    ->(k:Seq<u8>)
    requires att::authenticated(p,root,b,t,out),
    ensures signing_key(b,k), exists|e:cose::Envelope| #[trigger] cose::original_fields(b,e) && sig::valid(e.signature@)
        && p.signature_valid(k,P::sha384(doc::signing_bytes(e.protected@,e.payload@)),e.signature@),
{
    let (e,v,k)=choose|e:cose::Envelope,v:doc::ParsedClaims,k:Seq<u8>|
        #[trigger] cose::original_fields(b,e) && #[trigger] att::parsed(e.payload@,v)
        && #[trigger] sig::point_encoding(k)
        && cert::certified(p,root,v.certificate@,v.cabundle@.map(|i:int,b:&[u8]| b@),t,k)
        && sig::valid(e.signature@)
        && p.signature_valid(k,P::sha384(doc::signing_bytes(e.protected@,e.payload@)),e.signature@);
    let x=doc::path_input(v);
    assert(v.cabundle@.map(|i:int,b:&[u8]| b@) =~= x.2);
    let (ps,lp)=choose|ps:Seq<cert::Profile>,lp:cert::Profile|
        #[trigger] cert::chain_profiles(p,root,x.2,t,ps) && #[trigger] cert::certificate_profile(x.1,lp)
        && cert::point_bytes(x.1,lp)==k;
    cert::profile_key(x.1,lp);
    assert forall|i:int| 0<=i<x.2.len() implies has_key(#[trigger] x.2[i]) by {
        cert::profile_key(x.2[i],ps[i]);
    }
    assert(path_keys(x,k) && encoded_path(b,x));
    k
}

pub proof fn claims_have_signer<A:nitro::Authority>(bytes:Seq<u8>,c:client::Claims)
    requires nitro::authenticated::<A>(bytes,c),
    ensures exists|k:Seq<u8>| signing_key(bytes,k),
{
    let (a,t,out)=choose|a:A,t:u64,out:att::Accepted|
        #[trigger] att::authenticated(&a,A::trust_root(),bytes,t,&out) && nitro::maps(&out,c);
    certified_signer(&a,A::trust_root(),bytes,t,&out);
}

pub open spec fn ruled_out<P:att::Primitives>(p:&P,b:Seq<u8>)->bool {
    forall|root:Seq<u8>,t:u64,out:att::Accepted| !#[trigger] att::authenticated(p,root,b,t,&out)
}

pub open spec fn signature_possible<P:att::Primitives>(p:&P,b:Seq<u8>)->bool {
    exists|e:cose::Envelope,k:Seq<u8>| #[trigger] cose::original_fields(b,e)
        && #[trigger] signing_key(b,k) && sig::valid(e.signature@)
        && p.signature_valid(k,P::sha384(doc::signing_bytes(e.protected@,e.payload@)),e.signature@)
}

// Only a possible positive verdict on these original operands must transfer
// from the live authority to the replay authority.
pub proof fn transfer_negative<P:att::Primitives,Q:att::Primitives>(replay:&P,live:&Q,b:Seq<u8>)
    requires !signature_possible(replay,b),
        forall|e:cose::Envelope,k:Seq<u8>| #[trigger] cose::original_fields(b,e)
            && #[trigger] signing_key(b,k) && sig::valid(e.signature@)
            && live.signature_valid(k,Q::sha384(doc::signing_bytes(e.protected@,e.payload@)),e.signature@)
            ==> replay.signature_valid(k,P::sha384(doc::signing_bytes(e.protected@,e.payload@)),e.signature@),
    ensures ruled_out(live,b),
{
    assert forall|root:Seq<u8>,t:u64,out:att::Accepted| !#[trigger] att::authenticated(live,root,b,t,&out) by {
        if att::authenticated(live,root,b,t,&out) {
            let k=certified_signer(live,root,b,t,&out);
            let e=choose|e:cose::Envelope| #[trigger] cose::original_fields(b,e) && sig::valid(e.signature@)
                && live.signature_valid(k,Q::sha384(doc::signing_bytes(e.protected@,e.payload@)),e.signature@);
            assert(signature_possible(replay,b));
        }
    }
}

// None records an unavailable hash separately from a definite rejection.
pub fn cose_signature<P:att::Primitives>(p:&P,bytes:&[u8])->(result:Option<bool>)
    ensures result==Some(false) ==> ruled_out(p,bytes@) && !signature_possible(p,bytes@),
        result==Some(true) ==> signature_possible(p,bytes@),
{
    let key=match public_signer(bytes) {Some(k)=>k,None=>{
        assert forall|root:Seq<u8>,t:u64,out:att::Accepted| !#[trigger] att::authenticated(p,root,bytes@,t,&out) by {
            if att::authenticated(p,root,bytes@,t,&out) {certified_signer(p,root,bytes@,t,&out);}
        }
        return Some(false)
    }};
    let e=match cose::decode(bytes) {Some(e)=>e,None=>return Some(false)};
    let signed=match doc::signature_structure(e.protected,e.payload) {Some(s)=>s,None=>return Some(false)};
    let digest=match p.hash384(&signed) {Some(d)=>d,None=>return None};
    let ok=sig::verify(p,key,&digest,e.signature);
    proof {
        if !ok {
            assert forall|f:cose::Envelope,k:Seq<u8>| #[trigger] cose::original_fields(bytes@,f)
                && #[trigger] signing_key(bytes@,k) && sig::valid(f.signature@) implies
                !p.signature_valid(k,P::sha384(doc::signing_bytes(f.protected@,f.payload@)),f.signature@) by {
                same_payload(bytes@,e.layout@,f.layout@);
                assert(e.protected@==f.protected@ && e.signature@==f.signature@);
            }
            transfer_negative(p,p,bytes@);
        }
    }
    Some(ok)
}
}
