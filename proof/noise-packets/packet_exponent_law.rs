use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse};
use confined_boundary::{challenge_sampling as finite, noise_encoding as bytes, public_key_sampling as scalar};

verus! {
// DH_X25519_expth samples 8*n with 2^251 <= n < 2^252. Its ambient
// exponent type takes residues modulo 8*q*q', for the curve and twist orders.
pub open spec fn size() -> nat { scalar::alphabet() }
pub open spec fn twist_prime() -> nat { (4*size()-9-2*scalar::offset()) as nat }
pub open spec fn modulus() -> nat { 8*scalar::order()*twist_prime() }
pub open spec fn exponent(i:nat) -> nat { (8*(size()+i)) % modulus() }
pub open spec fn supported(e:nat) -> bool { 8*size()<=e<16*size() && e%8==0 }
pub open spec fn slot(e:nat) -> nat { (e/8-size()) as nat }

pub proof fn parameters()
    ensures size()==finite::power(2,251), 2*size()<scalar::order(),
        2*size()<twist_prime(), 16*size()<modulus(), size()>0,
{
    scalar::constants();
    assert(2*size()<twist_prime()) by(compute);
    assert(16*size()<modulus()) by(compute);
}

pub proof fn encode(i:nat)
    requires i<size(),
    ensures supported(exponent(i)), slot(exponent(i))==i,
        scalar::scalar(scalar::encode(i))==exponent(i),
        0<(size()+i)%scalar::order() && 0<(size()+i)%twist_prime(),
{
    parameters();
    scalar::decode_index(i);
    let n=size()+i;
    let e=8*n;
    lemma_fundamental_div_mod_converse(e as int,modulus() as int,0,e as int);
    lemma_fundamental_div_mod_converse(n as int,scalar::order() as int,0,n as int);
    lemma_fundamental_div_mod_converse(n as int,twist_prime() as int,0,n as int);
    lemma_fundamental_div_mod_converse(e as int,8,n as int,0);
}

pub proof fn decode(e:nat)
    requires supported(e),
    ensures slot(e)<size(), exponent(slot(e))==e,
{
    lemma_fundamental_div_mod(e as int,8);
    parameters();
    assert(e==8*(e/8));
    encode(slot(e));
    lemma_fundamental_div_mod_converse(e as int,modulus() as int,0,e as int);
}

// There is one winning slot for a supported point and none elsewhere.
pub proof fn point(e:nat,i:nat)
    requires i<size(),
    ensures (exponent(i)==e) == (supported(e) && i==slot(e)),
{
    encode(i);
    if supported(e) { decode(e); }
}

pub open spec fn raw_slot(raw:Seq<u8>) -> nat { scalar::index(bytes::clamp_model(raw)) }
pub open spec fn raw(i:nat,removed:u8) -> Seq<u8> { bytes::restore(scalar::encode(i),removed) }

pub proof fn raw_forward(i:nat,removed:u8)
    requires i<size(), removed<32,
    ensures raw(i,removed).len()==32, raw_slot(raw(i,removed))==i,
        bytes::removed_bits(raw(i,removed))==removed,
        scalar::scalar(bytes::clamp_model(raw(i,removed)))==exponent(i),
{
    encode(i);
    scalar::decode_index(i);
    bytes::clamped_seed_roundtrip(scalar::encode(i),removed);
}

pub proof fn raw_reverse(seed:Seq<u8>)
    requires seed.len()==32,
    ensures raw_slot(seed)<size(), bytes::removed_bits(seed)<32,
        raw(raw_slot(seed),bytes::removed_bits(seed))==seed,
        scalar::scalar(bytes::clamp_model(seed))==exponent(raw_slot(seed)),
{
    bytes::raw_seed_roundtrip(seed);
    scalar::encode_index(bytes::clamp_model(seed));
    encode(raw_slot(seed));
}

// Number ordered independent draws by row*size + column. The complete
// collision set is the diagonal; its rank and inverse use exactly size slots.
pub open spec fn duplicate(row:nat) -> nat { row*size()+row }
pub open spec fn hit(t:nat) -> bool { exponent(t/size())==exponent(t%size()) }

pub proof fn diagonal_forward(i:nat)
    requires i<size(),
    ensures duplicate(i)<size()*size(), duplicate(i)/size()==i, hit(duplicate(i)),
{
    parameters();
    assert(duplicate(i)<size()*size()) by(nonlinear_arith) requires i<size();
    lemma_fundamental_div_mod_converse(duplicate(i) as int,size() as int,i as int,i as int);
}

pub proof fn diagonal_reverse(t:nat)
    requires t<size()*size(),
    ensures t/size()<size(), hit(t)==(t==duplicate(t/size())),
{
    parameters();
    let i=t/size();
    let j=t%size();
    lemma_fundamental_div_mod(t as int,size() as int);
    assert(i<size()) by(nonlinear_arith) requires t==i*size()+j, t<size()*size(),size()>0;
    encode(i); encode(j);
}
}
