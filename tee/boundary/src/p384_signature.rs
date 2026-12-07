//! Fixed-width ECDSA P-384 signature representation for Nitro certificates and COSE.
use crate::attestation_path::Primitives;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::attestation_parser::be;

verus! {

// NIST SP 800-186, section 3.2.1.4, group order n for P-384.
pub const ORDER: [u8; 48] = [
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xc7, 0x63, 0x4d, 0x81, 0xf4, 0x37, 0x2d, 0xdf,
    0x58, 0x1a, 0x0d, 0xb2, 0x48, 0xb0, 0xa7, 0x7a,
    0xec, 0xec, 0x19, 0x6a, 0xcc, 0xc5, 0x29, 0x73,
];

// NIST P-384 base field, p = 2^384 - 2^128 - 2^96 + 2^32 - 1.
pub const FIELD_PRIME: [u8; 48] = [
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe,
    0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff,
];

pub open spec fn field_prime() -> int { 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319int }

pub open spec fn group_order() -> int { 39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643int }

proof fn order_bytes()
    ensures be(ORDER@,0,48)==group_order(),
{
    assert(be(ORDER@,0,48)==group_order()) by(compute);
}

pub open spec fn scalar(bytes:Seq<u8>)->bool {
    bytes.len()==48 && 0 < be(bytes,0,48) < group_order()
}

pub open spec fn valid(signature:Seq<u8>)->bool {
    signature.len()==96 && scalar(signature.take(48)) && scalar(signature.skip(48))
}

pub fn components(signature:&[u8])->(pair:Option<(&[u8],&[u8])>)
    ensures match pair {
        Some((r,s))=>signature@.len()==96 && r@==signature@.take(48) && s@==signature@.skip(48),
        None=>signature@.len()!=96,
    },
{
    if signature.len()!=96 {return None;}
    Some((&signature[..48],&signature[48..]))
}

fn bounded(bytes:&[u8],upper:&[u8;48],allow_zero:bool)->(valid:bool)
    requires bytes@.len()==48,
    ensures 0<=be(bytes@,0,48), valid==(be(bytes@,0,48)<be(upper@,0,48) && (allow_zero || 0<be(bytes@,0,48))),
{
    let mut i=0usize;
    let mut nonzero=false;
    let mut smaller=false;
    let mut larger=false;
    while i<48
        invariant bytes@.len()==48, i<=48,
            nonzero == (be(bytes@,0,i as nat)>0),
            smaller == (be(bytes@,0,i as nat)<be(upper@,0,i as nat)),
            larger == (be(bytes@,0,i as nat)>be(upper@,0,i as nat)),
            be(bytes@,0,i as nat)>=0,
        decreases 48-i,
    {
        let b=bytes[i];
        if !smaller && !larger {
            smaller=b<upper[i];
            larger=b>upper[i];
        }
        nonzero=nonzero || b!=0;
        assert(be(bytes@,0,(i+1) as nat)==be(bytes@,0,i as nat)*256+b as int);
        assert(be(upper@,0,(i+1) as nat)==be(upper@,0,i as nat)*256+upper@[i as int] as int);
        i+=1;
    }
    smaller && (allow_zero || nonzero)
}

fn in_range(bytes:&[u8])->(valid:bool)
    requires bytes@.len()==48,
    ensures valid==scalar(bytes@),
{
    proof {order_bytes();}
    bounded(bytes,&ORDER,false)
}

pub open spec fn coordinate(bytes:Seq<u8>)->bool {
    bytes.len()==48 && 0<=be(bytes,0,48)<field_prime()
}

fn in_field(bytes:&[u8])->(valid:bool)
    requires bytes@.len()==48,
    ensures valid==coordinate(bytes@),
{
    assert(be(FIELD_PRIME@,0,48)==field_prime()) by(compute);
    bounded(bytes,&FIELD_PRIME,true)
}

/// SEC 1 encodings accepted for the Nitro P-384 subject public key.
pub open spec fn point_encoding(point:Seq<u8>)->bool {
    (point.len()==49 && (point[0]==2 || point[0]==3) && coordinate(point.skip(1)))
    || (point.len()==97 && point[0]==4 && coordinate(point.subrange(1,49))
        && coordinate(point.skip(49)))
}

pub fn canonical_point(point:&[u8])->(ok:bool)
    ensures ok==point_encoding(point@),
{
    if point.len()==49 {
        (point[0]==2 || point[0]==3) && in_field(&point[1..])
    } else if point.len()==97 {
        point[0]==4 && in_field(&point[1..49]) && in_field(&point[49..])
    } else { false }
}

/// The native point, digest and signature bytes are exactly those supplied by the
/// certificate or COSE path. Both positive scalars must be below the group order.
pub fn verify<P:Primitives>(p:&P,point:&[u8],digest:&[u8;48],signature:&[u8])->(ok:bool)
    ensures ok == (valid(signature@) && p.signature_valid(point@,*digest,signature@)),
{
    let (r,s)=match components(signature) {Some(pair)=>pair,None=>return false};
    in_range(r) && in_range(s) && p.verify_signature(point,digest,signature)
}
}
