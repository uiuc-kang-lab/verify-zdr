//! Preconditions needed to use two actual response samples as a private menu.
use vstd::prelude::*;
#[path = "../choice.rs"]
mod choice;
use choice::{Fork, Policy, Source};

verus! {

/// Both arms must answer one public address selected before the private bit.
/// A pair of socket-specific returns contributes at most one qualified completion.
pub proof fn distinct_sockets<A>(left: Source<A>, right: Source<A>, a: A, b: A)
    requires
        left.observed.menu == right.observed.menu,
        a != b,
        left.observed.returned matches Some(h) ==> h.address == a,
        right.observed.returned matches Some(h) ==> h.address == b,
    ensures
        !(left.qualified() && right.qualified()),
        choice::vote(left.observed) + choice::vote(right.observed) <= 1,
        (if left.qualified() { 1nat } else { 0nat })
            + (if right.qualified() { 1nat } else { 0nat }) <= 1,
{}

/// Reusing the same socket across the three public profile settings preserves the
/// genuine source header. Opposite private choices still cannot both qualify.
pub proof fn unchanged_return<A>(left: Source<A>, right: Source<A>)
    requires
        left.observed.menu == right.observed.menu,
        !left.observed.bit, right.observed.bit,
        left.observed.returned == right.observed.returned,
    ensures
        !(left.qualified() && right.qualified()),
        choice::vote(left.observed) + choice::vote(right.observed) <= 1,
{}

/// Any single faithfully delivered unequal field rules out equal complete live paths.
/// The projection can examine the complete past and the current release.
pub proof fn separated_view<S,V,C,A,O>(
    f: Fork<S,V,C,A>, p: Policy<S,V,C,A>,
    field: spec_fn(Seq<(V,C)>, (V,C)) -> O,
)
    requires
        f.left.deadline.is_some(),
        f.right.deadline.is_some(),
        field(f.left.earlier, f.left.deadline.unwrap())
            != field(f.right.earlier, f.right.deadline.unwrap()),
    ensures f.exceptional(p) == 1,
{}

}
