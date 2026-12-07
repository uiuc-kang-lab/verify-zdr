use confined_boundary::challenge_sampling as finite;
use confined_boundary::noise_nk::{Primitives, Secret};
use vstd::prelude::*;

#[path = "../ideal-attestation/packet_advantage_arithmetic.rs"]
mod arithmetic;
use arithmetic::packet_math;

verus! {
pub open spec fn width() -> nat { 32 }
pub open spec fn cardinality() -> nat { finite::power(2, 256) }

pub proof fn width_count()
    ensures cardinality() == finite::power(256, width()), cardinality() > 0,
{
    finite::challenge_space();
    assert(finite::power(2, 256) == finite::space()) by(compute);
}

pub proof fn encode(output: Seq<u8>)
    requires output.len() == width(),
    ensures finite::rank(output) < cardinality(),
        finite::bytes(finite::rank(output), width()) == output,
{
    width_count();
    finite::byte_roundtrip(output);
}

pub proof fn decode(index: nat)
    requires index < cardinality(),
    ensures finite::bytes(index, width()).len() == width(),
        finite::rank(finite::bytes(index, width())) == index,
{
    width_count();
    finite::rank_roundtrip(index, width());
}

// The executable NK primitive returns a value of the proposed carrier.
pub fn hash<P: Primitives>(p: &mut P, left: &[u8], right: &[u8]) -> (s: P::Secret)
    ensures s.view() == P::sha(left@ + right@),
        finite::rank(s.view()) < cardinality(),
        finite::bytes(finite::rank(s.view()), width()) == s.view(),
{
    let s = p.hash(left, right);
    proof { encode(s.view()); }
    s
}

// Cross multiplication preserves this term at the calculator's common scale.
pub proof fn contribution(config_queries: nat, scale: nat)
    requires scale > 0, scale % cardinality() == 0,
    ensures (2 * config_queries * (scale / cardinality())) * cardinality() == 2 * config_queries * scale,
{
    width_count();
    packet_math::scale_fraction(2 * config_queries, cardinality(), scale);
}
}
