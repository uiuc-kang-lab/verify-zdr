//! Generic sums used to identify the original finite count and its rearrangement.
use roster::{finite as f, split_law as split};
use vstd::prelude::*;

verus! {

pub proof fn equal(n: nat, a: spec_fn(nat) -> nat, b: spec_fn(nat) -> nat)
    requires forall|i: nat| i < n ==> #[trigger] a(i) == b(i),
    ensures f::sum(n, a) == f::sum(n, b),
{
    split::ext(n, a, b);
}

proof fn append(start: nat, n: nat, value: spec_fn(nat) -> nat)
    ensures f::sum(start + n, value) ==
        f::sum(start, value) + f::sum(n, |j: nat| value(start + j)),
    decreases n,
{
    if n > 0 { append(start, (n - 1) as nat, value); }
}

pub proof fn grid(n: nat, m: nat, value: spec_fn(nat) -> nat)
    ensures f::sum(n * m, value) == f::sum(n, |i: nat| f::sum(m, |j: nat| value(i * m + j))),
    decreases n,
{
    if n > 0 {
        let before = (n - 1) as nat;
        grid(before, m, value);
        append(before * m, m, value);
        assert(n * m == before * m + m) by(nonlinear_arith) requires n == before + 1;
    } else {
        assert(n * m == 0) by(nonlinear_arith) requires n == 0;
    }
}

pub proof fn same_sum(n: nat, start: nat, value: spec_fn(nat) -> nat)
    ensures f::sum(n, |i: nat| value(start + i)) == crate::variation::sum(start, n, value),
    decreases n,
{
    if n > 0 { same_sum((n - 1) as nat, start, value); }
}

proof fn add(n: nat, a: spec_fn(nat) -> nat, b: spec_fn(nat) -> nat)
    ensures f::sum(n, |i: nat| a(i) + b(i)) == f::sum(n, a) + f::sum(n, b),
    decreases n,
{
    if n > 0 { add((n - 1) as nat, a, b); }
}

pub proof fn transpose(rows: nat, cols: nat, g: spec_fn(nat, nat) -> nat)
    ensures f::sum(rows, |i: nat| f::sum(cols, |j: nat| g(i,j)))
        == f::sum(cols, |j: nat| f::sum(rows, |i: nat| g(i,j))),
    decreases rows,
{
    if rows == 0 {
        equal(cols, |j: nat| f::sum(rows, |i: nat| g(i,j)), |_: nat| 0nat);
        split::constant(cols, 0);
    } else {
        let r = (rows - 1) as nat;
        transpose(r, cols, g);
        let a = |j: nat| f::sum(r, |i: nat| g(i,j));
        let b = |j: nat| g(r,j);
        add(cols, a, b);
        equal(cols, |j: nat| f::sum(rows, |i: nat| g(i,j)), |j: nat| a(j) + b(j));
        let row = |i: nat| f::sum(cols, |j: nat| g(i,j));
        assert(f::sum(rows, row) == f::sum(r, row) + row(r));
        assert(row(r) == f::sum(cols, b));
        assert(f::sum(r, row) == f::sum(cols, a));
    }
}

} // verus!
