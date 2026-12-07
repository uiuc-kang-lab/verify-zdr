//! Mathematical consequences of the complete destination-store footprint of one copy.
use vstd::prelude::*;
pub mod selector;

verus! {

pub struct Store {
    pub address: int,
    pub width: nat,
}

pub open spec fn hits(s: Store, i: int) -> bool {
    s.address <= i < s.address + s.width
}

pub open spec fn touched(trace: Seq<Store>, i: int) -> bool {
    exists|k: int| 0 <= k < trace.len() && #[trigger] hits(trace[k], i)
}

pub open spec fn confined(trace: Seq<Store>, base: int, end: int) -> bool {
    forall|k: int| 0 <= k < trace.len() ==>
        base <= #[trigger] trace[k].address && trace[k].address + trace[k].width <= end
}

pub open spec fn covered(trace: Seq<Store>, lower: int, upper: int) -> bool {
    forall|i: int| lower <= i < upper ==> #[trigger] touched(trace, i)
}

/// Coverage composes even when the next loop iteration or tail revisits earlier bytes.
pub proof fn join(
    left: Seq<Store>, right: Seq<Store>, base: int, cut: int, end: int, outer_end: int,
)
    requires
        base <= cut <= end <= outer_end,
        confined(left, base, outer_end), confined(right, base, outer_end),
        covered(left, base, cut), covered(right, cut, end),
    ensures
        confined(left + right, base, outer_end),
        covered(left + right, base, end),
{
    let output = left + right;
    assert forall|k: int| 0 <= k < output.len() implies
            base <= #[trigger] output[k].address && output[k].address + output[k].width <= outer_end by {
        if k < left.len() {
            assert(output[k] == left[k]);
        } else {
            assert(output[k] == right[k - left.len()]);
        }
    }
    assert forall|i: int| base <= i < end implies #[trigger] touched(output, i) by {
        if i < cut {
            assert(touched(left, i));
            let k = choose|k: int| 0 <= k < left.len() && #[trigger] hits(left[k], i);
            assert(hits(output[k], i));
        } else {
            assert(touched(right, i));
            let k = choose|k: int| 0 <= k < right.len() && #[trigger] hits(right[k], i);
            assert(hits(output[left.len() + k], i));
        }
    }
}

pub proof fn precise(trace: Seq<Store>, base: int, end: int, i: int)
    requires base <= end, confined(trace, base, end), covered(trace, base, end),
    ensures touched(trace, i) == (base <= i < end),
{
    if touched(trace, i) {
        let k = choose|k: int| 0 <= k < trace.len() && #[trigger] hits(trace[k], i);
        assert(base <= trace[k].address && trace[k].address + trace[k].width <= end);
    }
}

/// An architectural store pair and its adjacent fields cover the same set of bytes.
pub proof fn paired(base: int, first: nat, second: nat, i: int)
    ensures hits(Store { address: base, width: first + second }, i) == (
        hits(Store { address: base, width: first }, i)
        || hits(Store { address: base + first, width: second }, i)
    ),
{}

pub open spec fn same_footprint(x: Seq<Store>, y: Seq<Store>) -> bool {
    forall|i: int| #[trigger] touched(x, i) == #[trigger] touched(y, i)
}

/// Equal complete footprints give equal ciphertext sizes whenever both response frames are reached.
pub proof fn equal_due_size(x: Seq<Store>, y: Seq<Store>, a: int, b: int, left: nat, right: nat)
    requires
        10 <= left <= 61450, 10 <= right <= 61450,
        same_footprint(x, y),
        confined(x, a, a + left), covered(x, a, a + left),
        confined(y, b, b + right), covered(y, b, b + right),
    ensures a == b && left == right && left + 16 == right + 16,
{
    precise(x, a, a + left, a);
    precise(y, b, b + right, a);
    precise(y, b, b + right, b);
    precise(x, a, a + left, b);
    precise(x, a, a + left, a + left - 1);
    precise(y, b, b + right, a + left - 1);
    precise(y, b, b + right, b + right - 1);
    precise(x, a, a + left, b + right - 1);
}

}
