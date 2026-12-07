//! Exact clamped-seed fibers on the finite NSM reply tapes for completed fills.
use crate::{challenge_sampling as finite, entropy_sampling as fill, noise_encoding as encoding};
use vstd::prelude::*;

verus! {
pub open spec fn clamp_all(raw: Seq<u8>, q: nat) -> Seq<u8>
    decreases q,
{
    if q == 0 { Seq::empty() } else {
        encoding::clamp_model(raw.take(32)) + clamp_all(raw.skip(32),(q-1) as nat)
    }
}

pub open spec fn valid(seeds: Seq<u8>, q: nat) -> bool
    decreases q,
{
    if q == 0 { seeds.len() == 0 } else {
        seeds.len() == 32*q && encoding::clamped(seeds.take(32)) && valid(seeds.skip(32),(q-1) as nat)
    }
}

pub open spec fn mask_index(raw: Seq<u8>, q: nat) -> nat
    decreases q,
{
    if q == 0 { 0 } else {
        encoding::removed_bits(raw.take(32)) as nat + 32*mask_index(raw.skip(32),(q-1) as nat)
    }
}

pub open spec fn restore_all(seeds: Seq<u8>, q: nat, i: nat) -> Seq<u8>
    decreases q,
{
    if q == 0 { Seq::empty() } else {
        encoding::restore(seeds.take(32),(i%32) as u8) + restore_all(seeds.skip(32),(q-1) as nat,i/32)
    }
}

proof fn parts(a: Seq<u8>, b: Seq<u8>)
    requires a.len() == 32,
    ensures (a+b).take(32) == a, (a+b).skip(32) == b,
{
    assert((a+b).take(32) =~= a);
    assert((a+b).skip(32) =~= b);
}

pub proof fn raw_inverse(raw: Seq<u8>, q: nat)
    requires raw.len() == 32*q,
    ensures valid(clamp_all(raw,q),q), mask_index(raw,q) < finite::power(32,q),
        restore_all(clamp_all(raw,q),q,mask_index(raw,q)) == raw,
    decreases q,
{
    if q == 0 {
        assert(raw =~= Seq::empty());
    } else {
        let r = (q-1) as nat;
        let seed = raw.take(32);
        let more = raw.skip(32);
        let first = encoding::clamp_model(seed);
        let remaining = clamp_all(more,r);
        encoding::raw_seed_roundtrip(seed);
        raw_inverse(more,r);
        parts(first,remaining);
        let bits = encoding::removed_bits(seed) as int;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(mask_index(raw,q) as int,32,
            mask_index(more,r) as int,bits);
        assert(seed+more =~= raw);
    }
}

pub proof fn clamped_inverse(seeds: Seq<u8>, q: nat, i: nat)
    requires valid(seeds,q), i < finite::power(32,q),
    ensures restore_all(seeds,q,i).len() == 32*q, clamp_all(restore_all(seeds,q,i),q) == seeds,
        mask_index(restore_all(seeds,q,i),q) == i,
    decreases q,
{
    if q == 0 {
        assert(seeds =~= Seq::empty());
    } else {
        let r = (q-1) as nat;
        let seed = seeds.take(32);
        let bits = (i%32) as u8;
        let first = encoding::restore(seed,bits);
        let more = restore_all(seeds.skip(32),r,i/32);
        encoding::clamped_seed_roundtrip(seed,bits);
        clamped_inverse(seeds.skip(32),r,i/32);
        parts(first,more);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i as int,32);
        assert(seed+seeds.skip(32) =~= seeds);
    }
}

/// The two finite coordinates number the unused reply bytes and five raw bits
/// from every clamped scalar. All valid target tuples have the same rectangle.
pub proof fn clamped_fiber_forward(extra: Seq<nat>, target: Seq<u8>, drop: nat, bits: nat)
    requires valid(target,extra.len()), drop < finite::power(256,fill::surplus(extra)),
        bits < finite::power(32,extra.len()),
    ensures ({
        let raw = fill::tape(extra,restore_all(target,extra.len(),bits),drop);
        let seeds = fill::selected(extra,raw);
        &&& raw.len() == fill::size(extra)
        &&& clamp_all(seeds,extra.len()) == target
        &&& fill::index(extra,raw) == drop
        &&& mask_index(seeds,extra.len()) == bits
    }),
{
    clamped_inverse(target,extra.len(),bits);
    fill::fiber_forward(extra,restore_all(target,extra.len(),bits),drop);
}

pub proof fn clamped_fiber_reverse(extra: Seq<nat>, raw: Seq<u8>)
    requires raw.len() == fill::size(extra),
    ensures ({
        let seeds = fill::selected(extra,raw);
        let target = clamp_all(seeds,extra.len());
        let bits = mask_index(seeds,extra.len());
        let drop = fill::index(extra,raw);
        &&& valid(target,extra.len())
        &&& drop < finite::power(256,fill::surplus(extra))
        &&& bits < finite::power(32,extra.len())
        &&& fill::tape(extra,restore_all(target,extra.len(),bits),drop) == raw
    }),
{
    fill::recover_tape(extra,raw);
    fill::fiber_reverse(extra,raw);
    raw_inverse(fill::selected(extra,raw),extra.len());
}

proof fn exponent_sum(a:nat, n:nat, m:nat)
    ensures finite::power(a,n+m) == finite::power(a,n)*finite::power(a,m),
    decreases m,
{
    if m>0 {
        let k=(m-1) as nat;
        exponent_sum(a,n,k);
        assert(finite::power(a,n+m)==finite::power(a,n)*finite::power(a,m)) by(nonlinear_arith)
            requires finite::power(a,n+m)==a*finite::power(a,n+k),
                finite::power(a,n+k)==finite::power(a,n)*finite::power(a,k),
                finite::power(a,m)==a*finite::power(a,k);
    } else {
        assert(n+m==n);
        assert(finite::power(a,m)==1);
        assert(finite::power(a,n)*finite::power(a,m)==finite::power(a,n)) by(nonlinear_arith)
            requires finite::power(a,m)==1;
    }
}

proof fn repeated_blocks(q:nat)
    ensures finite::power(256,32*q)==finite::power(finite::space(),q),
    decreases q,
{
    if q>0 {
        let r=(q-1) as nat;
        repeated_blocks(r);
        exponent_sum(256,32,32*r);
    }
}

proof fn product_power(a:nat,b:nat,q:nat)
    ensures finite::power(a*b,q)==finite::power(a,q)*finite::power(b,q),
    decreases q,
{
    if q>0 {
        let r=(q-1) as nat;
        product_power(a,b,r);
        assert(finite::power(a*b,q)==finite::power(a,q)*finite::power(b,q)) by(nonlinear_arith)
            requires finite::power(a*b,q)==a*b*finite::power(a*b,r),
                finite::power(a*b,r)==finite::power(a,r)*finite::power(b,r),
                finite::power(a,q)==a*finite::power(a,r), finite::power(b,q)==b*finite::power(b,r);
    } else {
        assert(finite::power(a*b,q)==1);
        assert(finite::power(a,q)==1 && finite::power(b,q)==1);
        assert(finite::power(a,q)*finite::power(b,q)==1) by(nonlinear_arith)
            requires finite::power(a,q)==1, finite::power(b,q)==1;
    }
}

pub open spec fn scalar_alphabet()->nat { finite::power(2,251) }

/// A uniform raw tape has 2^256 possible values per 32 returned bytes.
/// Dividing its size by any clamped tuple's common fiber leaves (2^251)^q.
pub proof fn denominator(extra:Seq<nat>)
    ensures finite::power(256,fill::size(extra)) ==
        finite::power(256,fill::surplus(extra))*finite::power(finite::space(),extra.len()),
        finite::power(256,fill::size(extra)) ==
        (finite::power(256,fill::surplus(extra))*finite::power(32,extra.len()))
            *finite::power(scalar_alphabet(),extra.len()),
{
    let q=extra.len();
    let u=fill::surplus(extra);
    exponent_sum(256,u,32*q);
    repeated_blocks(q);
    assert(finite::space()==32*scalar_alphabet()) by(compute);
    product_power(32,scalar_alphabet(),q);
    assert(finite::power(256,fill::size(extra))==
            (finite::power(256,u)*finite::power(32,q))*finite::power(scalar_alphabet(),q)) by(nonlinear_arith)
        requires finite::power(256,fill::size(extra))==finite::power(256,u)*finite::power(finite::space(),q),
            finite::power(finite::space(),q)==finite::power(32,q)*finite::power(scalar_alphabet(),q);
}
}
