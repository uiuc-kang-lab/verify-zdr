use vstd::prelude::*;
use vstd::arithmetic::power::pow;
use vstd::arithmetic::div_mod::lemma_mul_mod_noop_left;

verus! {

pub open spec fn power(base: int, exponent: nat) -> int
    decreases exponent
{
    if exponent == 0 { 1 } else { base * power(base, (exponent - 1) as nat) }
}

pub proof fn standard_power(base: int, exponent: nat)
    ensures power(base, exponent) == pow(base, exponent)
    decreases exponent
{
    reveal(pow);
    if exponent > 0 {
        standard_power(base, (exponent - 1) as nat);
    }
}

pub proof fn add_exponents(base: int, i: nat, j: nat)
    ensures power(base, i + j) == power(base, i) * power(base, j)
    decreases j
{
    if j > 0 {
        let prior = (j - 1) as nat;
        add_exponents(base, i, prior);
        assert(power(base, i + j) == base * power(base, i + prior));
        assert(base * (power(base, i) * power(base, prior)) ==
               power(base, i) * (base * power(base, prior))) by(nonlinear_arith);
    }
}

pub proof fn monotone(low: int, high: int, exponent: nat)
    requires 0 <= low <= high
    ensures 0 <= power(low, exponent) <= power(high, exponent)
    decreases exponent
{
    if exponent > 0 {
        let prior = (exponent - 1) as nat;
        monotone(low, high, prior);
        assert(0 <= low * power(low, prior) <= high * power(high, prior)) by(nonlinear_arith)
            requires 0 <= low <= high, 0 <= power(low, prior) <= power(high, prior);
    }
}

pub proof fn interval_branch(low: int, base: int, high: int, exponent: nat)
    requires 2 <= low <= base <= high,
             (power(low, exponent) >= 18446744073709551616int) ==
             (power(high, exponent) >= 18446744073709551616int)
    ensures (power(base, exponent) >= 18446744073709551616int) ==
            (power(low, exponent) >= 18446744073709551616int)
{
    monotone(low, base, exponent);
    monotone(base, high, exponent);
}

pub open spec fn encoded(base: int, exponent: nat, radix: int, modulus: int) -> int {
    (power(base, exponent) * radix) % modulus
}

pub proof fn spill_remainder(base: int, i: nat, j: nat, radix: int, modulus: int)
    requires modulus > 0
    ensures (encoded(base, i, radix, modulus) * power(base, j)) % modulus ==
            encoded(base, i + j, radix, modulus)
{
    lemma_mul_mod_noop_left(power(base,i)*radix, power(base,j), modulus);
    add_exponents(base, i, j);
    assert((power(base, i) * radix) * power(base, j) ==
           (power(base, i) * power(base, j)) * radix) by(nonlinear_arith);
}

pub proof fn positive_raw_power(base: int, exponent: nat)
    requires base >= 2
    ensures power(base, exponent) >= 1,
            exponent > 0 ==> power(base, exponent) >= 2
    decreases exponent
{
    if exponent > 0 {
        let prior = (exponent - 1) as nat;
        positive_raw_power(base, prior);
        assert(base * power(base, prior) >= 2) by(nonlinear_arith)
            requires base >= 2, power(base, prior) >= 1;
    }
}

pub proof fn retained_product_top(value: int, word: int, lower: int, upper: int)
    requires 0 < lower <= value < upper, word >= 1, value * word < upper
    ensures lower <= value * word < upper
{
    assert(value <= value * word) by(nonlinear_arith)
        requires value > 0, word >= 1;
}

pub proof fn product_width(value: int, word: int, modulus: int, radix: int)
    requires 0 <= value < modulus <= radix,
             0 < word < 18446744073709551616int
    ensures 0 <= value * word < radix * 18446744073709551616int
{
    assert(0 <= value * word < radix * 18446744073709551616int) by(nonlinear_arith)
        requires 0 <= value < modulus <= radix, 0 < word < 18446744073709551616int;
}

}
