//! An honest collector line can never complete as another enrolled notice,
//! even if the reader has seen only a prefix of that line.
use crate::wire;
use vstd::prelude::*;

verus! {

pub proof fn complete_prefix_identity(published: u64, value: bool, enrolled: u64, decoded: bool)
    requires wire::prefix(wire::line(published as nat, value), wire::line(enrolled as nat, decoded)),
    ensures published == enrolled, value == decoded,
{
    let source = wire::line(published as nat, value);
    let matched = wire::line(enrolled as nat, decoded);
    let h = wire::header().len();
    let left = wire::decimal(published as nat);
    let right = wire::decimal(enrolled as nat);
    wire::canonical_digits(published as nat);
    wire::canonical_digits(enrolled as nat);
    assert(wire::trailer(true)[0] == 44u8 && wire::trailer(false)[0] == 44u8);
    assert(wire::trailer(true)[12] == 116u8 && wire::trailer(false)[12] == 102u8);
    // The comma following the shorter numeral cannot match a decimal digit.
    if left.len() < right.len() {
        let i = h + left.len() as int;
        assert(source[i] == wire::trailer(value)[0]);
        assert(matched[i] == right[left.len() as int]);
        assert(source[i] == matched[i]);
        assert(48 <= right[left.len() as int]);
    } else if right.len() < left.len() {
        let i = h + right.len() as int;
        assert(matched[i] == wire::trailer(decoded)[0]);
        assert(source[i] == left[right.len() as int]);
        assert(source[i] == matched[i]);
        assert(48 <= left[right.len() as int]);
    }
    assert(left.len() == right.len());
    assert forall|i: int| 0 <= i < left.len() implies #[trigger] left[i] == right[i] by {
        let j = h + i;
        assert(left[i] == source[j] && right[i] == matched[j]);
        assert(source[j] == matched[j]);
    }
    assert(left =~= right);
    // The Boolean begins with either ASCII t or ASCII f.
    let j = h + left.len() + 12int;
    assert(source[j] == wire::trailer(value)[12]);
    assert(matched[j] == wire::trailer(decoded)[12]);
    assert(source[j] == matched[j]);
    if value != decoded { if value {} }
}

pub proof fn classify_honest_prefix(published: u64, value: bool, enrolled: u64, seen: Seq<u8>, bit: bool)
    requires
        wire::prefix(wire::line(published as nat, value), seen),
        wire::classify(enrolled, seen) == wire::Status::Complete(bit),
    ensures published == enrolled, value == bit, seen == wire::line(published as nat, value),
{
    assert(seen == wire::line(enrolled as nat, bit));
    complete_prefix_identity(published, value, enrolled, bit);
}

pub proof fn proper_prefix_waits(address: u64, bit: bool, seen: Seq<u8>)
    requires wire::prefix(wire::line(address as nat, bit), seen),
        seen.len() < wire::line(address as nat, bit).len(),
    ensures wire::classify(address, seen) == wire::Status::Pending,
{
    if let wire::Status::Complete(decoded) = wire::classify(address, seen) {
        classify_honest_prefix(address, bit, address, seen, decoded);
    }
}

pub proof fn foreign_line_stops(published: u64, bit: bool, enrolled: u64)
    requires published != enrolled,
    ensures wire::classify(enrolled, wire::line(published as nat, bit)) == wire::Status::Stopped,
{
    let seen = wire::line(published as nat, bit);
    if wire::prefix(wire::line(enrolled as nat, true), seen) {
        complete_prefix_identity(enrolled, true, published, bit);
    }
    if wire::prefix(wire::line(enrolled as nat, false), seen) {
        complete_prefix_identity(enrolled, false, published, bit);
    }
    assert(wire::prefix(seen, seen));
}

} // verus!
