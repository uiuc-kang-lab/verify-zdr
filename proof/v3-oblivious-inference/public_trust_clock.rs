use crate::attestation_path as cert;
// Included in public_nitro_structure to reuse the original COSE span proof.
verus! {
pub type PathInputs=(u64,Seq<u8>,Seq<Seq<u8>>);
pub open spec fn encoded_path(bytes:Seq<u8>,x:PathInputs)->bool {
    exists|e:cose::Envelope,v:doc::ParsedClaims| #[trigger] cose::original_fields(bytes,e)
        && #[trigger] att::parsed(e.payload@,v) && doc::path_input(v)==x
}
#[verifier::opaque]
pub open spec fn current_der(b:Seq<u8>,t:u64)->bool {
    exists|lo:u64,hi:u64| #[trigger] cert::encoded_dates(b,lo,hi) && lo<=t<=hi
}
pub open spec fn chain_dates(cs:Seq<Seq<u8>>,n:int,t:u64)->bool {
    forall|i:int| 0<=i<n ==> current_der(#[trigger] cs[i],t)
}
pub open spec fn possible_time(root:Seq<u8>,bytes:Seq<u8>,lo:u64,hi:u64)->bool {
    exists|x:PathInputs,t:u64| #[trigger] encoded_path(bytes,x) && #[trigger] att::fresh(x.0,t)
        && lo<=t<=hi && 0<x.2.len() && x.2[0]==root
        && current_der(x.1,t) && chain_dates(x.2,x.2.len() as int,t)
}

pub fn public_chain(bytes:&[u8])->(out:Option<doc::ParsedClaims<'_>>)
    ensures out matches Some(v) ==> encoded_path(bytes@,doc::path_input(v)),
        forall|x:PathInputs| #[trigger] encoded_path(bytes@,x) ==>
            (out matches Some(v) && x==doc::path_input(v)),
{
    let e=match cose::decode(bytes) {Some(e)=>e,None=>return None};
    let result=doc::public_path_fields(e.payload);
    proof {
        assert forall|x:PathInputs| #[trigger] encoded_path(bytes@,x) implies
            (result matches Some(v) && x==doc::path_input(v)) by {
            let (f,v)=choose|f:cose::Envelope,v:doc::ParsedClaims| #[trigger] cose::original_fields(bytes@,f)
                && #[trigger] att::parsed(f.payload@,v) && doc::path_input(v)==x;
            same_payload(bytes@,e.layout@,f.layout@);
        }
        if result is Some {assert(encoded_path(bytes@,doc::path_input(result->Some_0)));}
    }
    result
}

// Test one candidate second, including empty brackets and u64 endpoints.
pub fn fresh_in(stamp:u64,lo:u64,hi:u64)->(ok:bool)
    ensures ok==(exists|t:u64| lo<=t<=hi && #[trigger] att::fresh(stamp,t)),
{
    let first=if stamp<=30000 {0} else {(stamp-30000+999)/1000};
    let t=if lo>first {lo} else {first};
    let hit=t<=hi && cose::fresh_timestamp(stamp,t);
    proof {
        if hit {assert(att::fresh(stamp,t));}
        assert forall|s:u64| lo<=s<=hi && #[trigger] att::fresh(stamp,s) implies hit by {
            assert(first<=s);
            assert(t<=s);
        }
    }
    hit
}

pub open spec fn inside(w:Option<(u64,u64)>,t:u64)->bool {
    match w {Some((a,b))=>a<=t<=b,None=>false}
}

fn intersect(bytes:&[u8],w:Option<(u64,u64)>)->(out:Option<(u64,u64)>)
    ensures forall|t:u64| #[trigger] inside(out,t) == (inside(w,t) && current_der(bytes@,t)),
{
    reveal(current_der);
    let (lo,hi)=match w {Some(pair)=>pair,None=>return None};
    let (a,b)=match cert::dates(bytes) {Some(pair)=>pair,None=>return None};
    let start=if lo>a {lo} else {a};
    let end=if hi<b {hi} else {b};
    proof {
        assert(cert::encoded_dates(bytes@,a,b));
        assert forall|t:u64| a<=t<=b implies #[trigger] current_der(bytes@,t) by {};
    }
    if start>end {None} else {Some((start,end))}
}

fn chain_interval(v:&doc::ParsedClaims,lo:u64,hi:u64)->(out:Option<(u64,u64)>)
    ensures forall|t:u64| #[trigger] inside(out,t) == (lo<=t<=hi && current_der(v.certificate@,t)
            && chain_dates(doc::path_input(*v).2,v.cabundle@.len() as int,t)),
{
    let mut window=intersect(v.certificate,Some((lo,hi)));
    let ghost cs=doc::path_input(*v).2;
    let mut i=0usize;
    while i<v.cabundle.len()
        invariant i<=v.cabundle@.len(),cs==doc::path_input(*v).2,
            forall|t:u64| #[trigger] inside(window,t) == (lo<=t<=hi && current_der(v.certificate@,t)
                && chain_dates(cs,i as int,t)),
        decreases v.cabundle.len()-i,
    {
        let step=intersect(v.cabundle[i],window);
        proof {
            assert(v.cabundle@[i as int]@==cs[i as int]);
            assert forall|t:u64| #[trigger] inside(step,t) == (lo<=t<=hi && current_der(v.certificate@,t)
                    && chain_dates(cs,i as int+1,t)) by {
                assert(inside(step,t)==(inside(window,t) && current_der(cs[i as int],t)));
                assert(chain_dates(cs,i as int+1,t) == (chain_dates(cs,i as int,t) && current_der(cs[i as int],t)));
            }
        }
        window=step;
        i+=1;
    }
    window
}

pub fn trust_clock_possible(root:&[u8],bytes:&[u8],lo:u64,hi:u64)->(ok:bool)
    ensures ok==possible_time(root@,bytes@,lo,hi),
{
    let v=match public_chain(bytes) {Some(v)=>v,None=>return false};
    if v.cabundle.len()==0 {return false;}
    let anchor=doc::equal(root,v.cabundle[0]);
    let window=chain_interval(&v,lo,hi);
    proof {
        assert forall|t:u64| #[trigger] att::fresh(v.timestamp,t) implies
            inside(window,t)==(lo<=t<=hi && current_der(v.certificate@,t)
                && chain_dates(doc::path_input(v).2,v.cabundle@.len() as int,t)) by {};
    }
    let (a,b)=match window {Some(pair)=>pair,None=>return false};
    let clock=fresh_in(v.timestamp,a,b);
    proof {
        let x=doc::path_input(v);
        assert(x.2[0]==v.cabundle@[0]@);
        if anchor && clock {
            let t=choose|t:u64| a<=t<=b && #[trigger] att::fresh(v.timestamp,t);
            assert(encoded_path(bytes@,x) && att::fresh(x.0,t));
            assert(inside(window,t));
            assert(current_der(v.certificate@,t));
            assert(possible_time(root@,bytes@,lo,hi));
        }
    }
    anchor && clock
}

pub proof fn actual_time<P:att::Primitives>(p:&P,root:Seq<u8>,b:Seq<u8>,t:u64,out:&att::Accepted,lo:u64,hi:u64)
    requires att::authenticated(p,root,b,t,out),lo<=t<=hi,
    ensures possible_time(root,b,lo,hi),
{
    let (e,v,k)=choose|e:cose::Envelope,v:doc::ParsedClaims,k:Seq<u8>|
        #[trigger] cose::original_fields(b,e) && #[trigger] att::parsed(e.payload@,v) && att::fresh(v.timestamp,t)
        && #[trigger] sig::point_encoding(k)
        && crate::attestation_path::certified(p,root,v.certificate@,v.cabundle@.map(|i:int,b:&[u8]| b@),t,k);
    let x=doc::path_input(v);
    assert(encoded_path(b,x));
    assert(v.cabundle@.map(|i:int,b:&[u8]| b@) =~= x.2);
    let (ps,lp)=choose|ps:Seq<crate::attestation_path::Profile>,lp:crate::attestation_path::Profile|
        #[trigger] crate::attestation_path::chain_profiles(p,root,x.2,t,ps)
        && #[trigger] crate::attestation_path::certificate_profile(x.1,lp) && cert::current(lp,t);
    reveal(current_der);
    cert::profile_dates(x.1,lp);
    assert(current_der(x.1,t));
    assert forall|i:int| 0<=i<x.2.len() implies current_der(#[trigger] x.2[i],t) by {
        assert(cert::certificate_profile(x.2[i],ps[i]) && cert::current(ps[i],t));
        cert::profile_dates(x.2[i],ps[i]);
    }
    assert(x.2.len()>0 && x.2[0]==root);
    assert(att::fresh(x.0,t));
}

pub proof fn authenticated_clock<A:nitro::Authority>(b:Seq<u8>,c:client::Claims)
    requires nitro::authenticated::<A>(b,c),
    ensures possible_time(A::trust_root(),b,0,u64::MAX),
{
    let (a,t,out)=choose|a:A,t:u64,out:att::Accepted|
        #[trigger] att::authenticated(&a,A::trust_root(),b,t,&out) && nitro::maps(&out,c);
    actual_time(&a,A::trust_root(),b,t,&out,0,u64::MAX);
}
}

use crate::nitro_client::verify_claims_at;
verus! {
// Same executable body as the client adapter. A missing reading remains None.
pub fn verify_trust_observed<A:nitro::Authority>(a:&A,bytes:&[u8],read:&mut Ghost<Option<u64>>)
    ->(result:Option<client::Claims>)
    ensures result matches Some(c) ==> final(read)@ is Some && nitro::authenticated::<A>(bytes@,c) && !ruled_out(a,bytes@)
        && (forall|lo:u64,hi:u64| lo<=final(read)@->Some_0<=hi ==>
            #[trigger] possible_time(A::trust_root(),bytes@,lo,hi)),
{
    proof {*read=Ghost(None);}
    let now=match a.now() {Some(x)=>x,None=>return None};
    proof {*read=Ghost(Some(now));}
    let result=verify_claims_at(a,a.root(),bytes,now);
    proof {
        if result is Some {
            let c=result->Some_0;
            let out=choose|out:att::Accepted| #[trigger] att::authenticated(a,A::trust_root(),bytes@,now,&out)
                && nitro::maps(&out,c);
            assert(nitro::authenticated::<A>(bytes@,c));
            assert forall|lo:u64,hi:u64| lo<=now<=hi implies
                #[trigger] possible_time(A::trust_root(),bytes@,lo,hi) by {
                actual_time(a,A::trust_root(),bytes@,now,&out,lo,hi);
            }
        }
    }
    result
}
}
