use alloc::vec::Vec;
use vstd::prelude::*;
use crate::online_signing_adapter::Normalizer;
use crate::p384_signature as wire;
#[cfg(verus_keep_ghost)]
use crate::attestation_parser::be as source_be;

#[path = "field.rs"]
pub mod field;
use field::*;

verus! {

pub struct Keys;

pub open spec fn x_bytes(raw:Seq<u8>) -> Seq<u8> { raw.subrange(1,49) }
pub open spec fn x(raw:Seq<u8>) -> int { be(x_bytes(raw),48) }
pub open spec fn y(raw:Seq<u8>) -> int { be(raw.skip(49),48) }
pub open spec fn compressed(raw:Seq<u8>) -> bool {
    wire::point_encoding(raw) && raw.len()==49
}
pub open spec fn admitted_plain(raw:Seq<u8>) -> bool {
    wire::point_encoding(raw) && raw.len()==97 && pair(x(raw),y(raw))
}
pub open spec fn label(xb:Seq<u8>, odd:int) -> Seq<u8> {
    seq![(2+odd) as u8] + xb
}
pub open spec fn fallback(raw:Seq<u8>) -> Seq<u8> { seq![255u8] + raw }
pub open spec fn identity(raw:Seq<u8>) -> Seq<u8> {
    if compressed(raw) {raw}
    else if admitted_plain(raw) {label(x_bytes(raw),y(raw)%2)}
    else {fallback(raw)}
}

pub open spec fn denotes(raw:Seq<u8>, u:int, v:int) -> bool {
    wire::point_encoding(raw) && pair(u,v) && x(raw)==u
    && if raw.len()==49 {raw[0] as int == 2+v%2} else {y(raw)==v}
}

pub open spec fn valid(raw:Seq<u8>) -> bool {
    exists|u:int,v:int| #[trigger] denotes(raw,u,v)
}

proof fn source_agrees(a:Seq<u8>,n:nat)
    requires n<=a.len()
    ensures be(a,n)==source_be(a,0,n)
    decreases n
{
    if n>0 { source_agrees(a,(n-1) as nat); }
}

fn coordinate(raw:&[u8],start:usize) -> (out:FieldBytes)
    requires start+48<=raw.len()
    ensures out@ == raw@.subrange(start as int,start+48)
{
    let mut out=[0u8;48];
    let mut i=0usize;
    while i<48
        invariant i<=48,start+48<=raw.len(),
            forall|k:int| 0<=k<i ==> out@[k]==raw@[start+k]
        decreases 48-i
    {
        out[i]=raw[start+i];
        i+=1;
    }
    assert(out@ =~= raw@.subrange(start as int,start+48));
    out
}

fn tagged(raw:&[u8]) -> (out:Vec<u8>)
    ensures out@==fallback(raw@)
{
    let mut out=Vec::new();
    out.push(255u8);
    out.extend_from_slice(raw);
    assert(out@ =~= fallback(raw@));
    out
}

pub fn canonical_key(raw:&[u8]) -> (out:Vec<u8>)
    ensures out@==identity(raw@)
{
    if !wire::canonical_point(raw) { return tagged(raw); }
    if raw.len()==49 { let mut out=Vec::new(); out.extend_from_slice(raw); return out; }
    let xb=coordinate(raw,1);
    let yb=coordinate(raw,49);
    let p=prime_bytes();
    proof {
        assert(yb@ =~= raw@.skip(49));
        source_agrees(xb@,48);
        source_agrees(yb@,48);
    }
    if !on_curve(&xb,&yb,&p) {return tagged(raw);}
    let parity=raw[96]%2;
    proof {
        assert(value(yb)==256*be(yb@,47)+raw@[96] as int);
        assert(value(yb)%2==parity as int);
    }
    let mut out=Vec::new();
    out.push(2+parity);
    out.extend_from_slice(&xb);
    assert(out@ =~= label(xb@,value(yb)%2));
    out
}

impl Normalizer for Keys {
    open spec fn identity(raw:Seq<u8>)->Seq<u8> { identity(raw) }

    fn normalize(&self,raw:&[u8])->(out:Vec<u8>)
    { canonical_key(raw) }
}

/// The identifier of a validated mathematical point is the original X
/// payload preceded by the required Y-parity tag.
pub proof fn point_key(raw:Seq<u8>,u:int,v:int)
    requires denotes(raw,u,v)
    ensures identity(raw)==label(x_bytes(raw),v%2),
            identity(raw).len()==49,
            x_bytes(identity(raw))==x_bytes(raw),
            denotes(identity(raw),u,v)
{
    let k=label(x_bytes(raw),v%2);
    assert(x_bytes(raw).len()==48);
    assert(x_bytes(k) =~= x_bytes(raw));
    assert(k.skip(1) =~= x_bytes(raw));
    assert(x_bytes(raw) =~= if raw.len()==49 {raw.skip(1)} else {raw.subrange(1,49)});
    if raw.len()==49 {assert(raw =~= k);}
    assert(k[0] as int==2+v%2);
    assert(wire::coordinate(k.skip(1)));
    assert(wire::point_encoding(k));
}

/// This conclusion is exactly the hypothesis of stock P-384's
/// SEC1_COMPRESSED_UNIQUE, paired with equality of the two X coordinates.
pub proof fn keys_agree(a:Seq<u8>,b:Seq<u8>,x1:int,y1:int,x2:int,y2:int)
    requires denotes(a,x1,y1), denotes(b,x2,y2)
    ensures (identity(a)==identity(b)) == (x1==x2 && y1%2==y2%2)
{
    point_key(a,x1,y1);
    point_key(b,x2,y2);
    if x1==x2 && y1%2==y2%2 {
        unique_prefix(x_bytes(a),x_bytes(b),48);
        assert(x_bytes(a) =~= x_bytes(b));
    }
}

/// An invalid identifier is the original unliftable compressed byte string
/// or an injective tagged copy rejected by SEC 1.
pub proof fn invalid_image(raw:Seq<u8>)
    requires !valid(raw)
    ensures identity(raw)==raw || identity(raw)==fallback(raw)
{
    if admitted_plain(raw) { assert(denotes(raw,x(raw),y(raw))); }
}

/// Every malformed or off-curve input has its own identifier, disjoint from
/// valid point identities and from the identifiers of other invalid inputs.
pub proof fn invalid_is_singleton(a:Seq<u8>,b:Seq<u8>)
    requires !valid(a),identity(a)==identity(b)
    ensures a==b
{
    if admitted_plain(a) { assert(denotes(a,x(a),y(a))); }
    if admitted_plain(b) {
        point_key(b,x(b),y(b));
        if compressed(a) { assert(denotes(a,x(b),y(b))); }
    }
    if !compressed(a) && !compressed(b) && !admitted_plain(b) {
        assert(fallback(a).skip(1) =~= a);
        assert(fallback(b).skip(1) =~= b);
    }
}

/// The normalizer can be used as a verifier input under a point-based
/// verdict for the current fixed message/digest and scalar-valid signature.
/// An unliftable compressed key is an ordinary rejected SEC 1 input.
pub proof fn verdict_preserved(raw:Seq<u8>, verifier:spec_fn(Seq<u8>)->bool,
                               point_verdict:spec_fn(int,int)->bool)
    requires forall|r:Seq<u8>| !valid(r) ==> !#[trigger] verifier(r),
             forall|r:Seq<u8>,u:int,v:int| #[trigger] denotes(r,u,v) ==>
                verifier(r)==point_verdict(u,v)
    ensures verifier(raw)==verifier(identity(raw))
{
    if valid(raw) {
        let (u,v)=choose|u:int,v:int| #[trigger] denotes(raw,u,v);
        point_key(raw,u,v);
    } else if !compressed(raw) {
        if admitted_plain(raw) {assert(denotes(raw,x(raw),y(raw)));}
        assert(identity(raw)[0]==255);
        assert(!wire::point_encoding(identity(raw)));
        assert forall|u:int,v:int| !#[trigger] denotes(identity(raw),u,v) by {}
    }
}


/// The actual adapter only submits profile-accepted wire encodings. Rejecting
/// unliftable inputs in that domain and rejecting the tag sent on a failed
/// equation check suffice, even for a backend accepting other wire formats.
pub open spec fn in_domain(r:Seq<u8>) -> bool {
    wire::point_encoding(r) || (r.len()>0 && r[0]==255)
}

pub proof fn source_verdict(raw:Seq<u8>, verifier:spec_fn(Seq<u8>)->bool,
                            point_verdict:spec_fn(int,int)->bool)
    requires wire::point_encoding(raw),
             forall|r:Seq<u8>| in_domain(r) && !valid(r) ==> !#[trigger] verifier(r),
             forall|r:Seq<u8>,u:int,v:int| #[trigger] denotes(r,u,v) ==>
                verifier(r)==point_verdict(u,v)
    ensures verifier(raw)==verifier(identity(raw)),
            in_domain(identity(raw)),
            !valid(raw) ==> !verifier(identity(raw))
{
    let filtered=|r:Seq<u8>| in_domain(r) && verifier(r);
    assert forall|r:Seq<u8>| !valid(r) implies !#[trigger] filtered(r) by {}
    assert forall|r:Seq<u8>,u:int,v:int| #[trigger] denotes(r,u,v) implies
            filtered(r)==point_verdict(u,v) by {}
    if admitted_plain(raw) {
        point_key(raw,x(raw),y(raw));
    } else if !compressed(raw) { assert(identity(raw)[0]==255); }
    verdict_preserved(raw,filtered,point_verdict);
}
}
