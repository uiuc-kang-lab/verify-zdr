use vstd::prelude::*;

verus! {

// FIPS 180-4, section 5.1.1: append 0x80, zero bytes up to offset 56,
// then the 8-byte big-endian bit length. n is a whole-byte message length.
pub open spec fn zero_bytes(n: nat) -> nat {
    let rem = n % 64;
    if rem <= 55 { (55 - rem) as nat } else { (119 - rem) as nat }
}

pub open spec fn blocks(n: nat) -> nat {
    (n + 72) / 64
}

pub proof fn bounds(n: nat)
    ensures
        zero_bytes(n) < 64,
        n + 1 + zero_bytes(n) + 8 == 64 * blocks(n),
        n + 9 <= 64 * blocks(n) <= n + 72,
        26 <= n <= 61466 ==> 1 <= blocks(n) <= 961,
{
    assert(n == 64 * (n / 64) + n % 64);
}

pub open spec fn total_bytes(lens: Seq<nat>) -> nat
    decreases lens.len(),
{
    if lens.len() == 0 { 0 } else { total_bytes(lens.drop_last()) + lens.last() }
}

pub open spec fn total_blocks(lens: Seq<nat>) -> nat
    decreases lens.len(),
{
    if lens.len() == 0 { 0 } else { total_blocks(lens.drop_last()) + blocks(lens.last()) }
}

// Calls that stop before hashing do not contribute a row to lens.
pub proof fn aggregate(lens: Seq<nat>)
    requires forall|i: int| 0 <= i < lens.len() ==> 26 <= #[trigger] lens[i] <= 61466,
    ensures
        (total_bytes(lens) + 9 * lens.len() + 63) / 64 <= total_blocks(lens),
        total_blocks(lens) <= (total_bytes(lens) + 72 * lens.len()) / 64,
        total_blocks(lens) <= 961 * lens.len(),
    decreases lens.len(),
{
    if lens.len() > 0 {
        let prior = lens.drop_last();
        assert(forall|i: int| 0 <= i < prior.len() ==> #[trigger] prior[i] == lens[i]);
        aggregate(prior);
        bounds(lens.last());
    }
}

pub proof fn boundaries()
    ensures
        blocks(26) == 1, blocks(55) == 1, blocks(56) == 2, blocks(64) == 2,
        blocks(61431) == 960, blocks(61432) == 961, blocks(61466) == 961,
        64 * blocks(56) == 56 + 72, 64 * blocks(55) == 55 + 9,
{}
}
