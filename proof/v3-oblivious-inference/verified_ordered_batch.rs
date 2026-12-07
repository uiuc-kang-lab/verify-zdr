//! Fixed-width candidate insertion and masked publication to the caller's scratch.
use super::{byte_slots, pack, scan_all, Batch, Slot, EMPTY, TEMPLATE_BYTES, TokenizerError};
use super::super::combining;
#[cfg(verus_keep_ghost)]
use super::super::{combining_value, insertion_at, insert_value, insert_many, decomposition_scan};
use vstd::prelude::*;
#[path = "fixed_order.rs"]
mod fixed_order;

verus! {
struct Ordered([u64;165]);
}

impl Drop for Ordered {
    fn drop(&mut self) {
        self.0.fill(0);
        core::hint::black_box(&self.0);
    }
}

verus! {
spec fn present(slots: Seq<Slot>, k: int) -> bool {
    slots[k / 4].scalar != byte_slots::INACTIVE && k % 4 < slots[k / 4].length
}

// Actual unfiltered slot/part order, with padding and inactive candidates removed.
spec fn candidates(slots: Seq<Slot>, n: nat) -> Seq<u32>
    decreases n
{
    if n == 0 { Seq::empty() } else {
        let k = n as int - 1;
        let before = candidates(slots, k as nat);
        if present(slots, k) { before.push(slots[k / 4].parts@[k % 4]) } else { before }
    }
}

spec fn kept(parts: Seq<u32>) -> Seq<u32> {
    insert_many(Seq::empty(),parts,if parts.len() <= 165 {parts.len()} else {165})
}

spec fn represents(rows: Seq<u64>, chars: Seq<u32>) -> bool {
    chars.len() <= rows.len() && forall|j: int| 0 <= j < chars.len() ==>
        (#[trigger] rows[j] as u32) == chars[j] && rows[j] >> 32 == combining_value(chars[j]) as u64
}

proof fn same_position(rows: Seq<u64>, chars: Seq<u32>, n: nat, cp: u32)
    requires represents(rows,chars), n <= chars.len()
    ensures fixed_order::position(rows,n,combining_value(cp)) == insertion_at(chars,cp,n as int)
    decreases n
{
    reveal(insertion_at);
    if n > 0 {
        assert((rows[n-1] >> 32) == combining_value(chars[n-1]) as u64);
        same_position(rows,chars,(n-1) as nat,cp);
    }
}

proof fn same_prefix(xs: Seq<u32>, ys: Seq<u32>, n: nat)
    requires n <= xs.len(), n <= ys.len(), xs.take(n as int) == ys.take(n as int)
    ensures insert_many(Seq::empty(),xs,n) == insert_many(Seq::empty(),ys,n)
    decreases n
{
    reveal(insert_many);
    if n > 0 {
        assert(xs.take(n as int)[n-1] == ys.take(n as int)[n-1]);
        assert(xs.take(n as int)[n-1] == xs[n-1]);
        assert(ys.take(n as int)[n-1] == ys[n-1]);
        assert(xs[n-1] == ys[n-1]);
        assert(xs.take(n-1) =~= ys.take(n-1));
        same_prefix(xs,ys,(n-1) as nat);
    }
}

proof fn append_part(parts: Seq<u32>, cp: u32)
    ensures kept(parts.push(cp)) == (if parts.len() < 165 { insert_value(kept(parts),cp) } else { kept(parts) })
{
    reveal(insert_many);
    let n = if parts.len() <= 165 { parts.len() } else {165};
    assert(parts.take(n as int) =~= parts.push(cp).take(n as int));
    same_prefix(parts,parts.push(cp),n);
}

// Interpret the low words and the cached classes after the actual masked insertion.
proof fn inserted(before: Seq<u64>, after: Seq<u64>, chars: Seq<u32>, cp: u32, active: bool)
    requires represents(before,chars), before.len() == 165, after.len() == 165,
        active ==> chars.len() < 165,
        ({
            let at = fixed_order::position(before,chars.len(),combining_value(cp));
            &&& 0 <= at <= chars.len()
            &&& forall|j:int| 0 <= j < 165 ==> #[trigger] after[j] ==
                if active && j == at { ((combining_value(cp) as u64) << 32) | cp as u64 }
                else if active && at < j <= chars.len() { before[j-1] }
                else { before[j] }
        }),
    ensures represents(after,if active {insert_value(chars,cp)} else {chars}),
        (if active {insert_value(chars,cp)} else {chars}).len() == chars.len() + if active {1int} else {0},
{
    same_position(before,chars,chars.len(),cp);
    if active {
        let at = insertion_at(chars,cp,chars.len() as int);
        let result = insert_value(chars,cp);
        let cc = combining_value(cp);
        assert(((((cc as u64) << 32) | cp as u64) as u32) == cp &&
               ((((cc as u64) << 32) | cp as u64) >> 32) == cc as u64) by(bit_vector);
        assert forall|j:int| 0 <= j < result.len() implies
            (#[trigger] after[j] as u32) == result[j] && after[j] >> 32 == combining_value(result[j]) as u64 by {
            if j < at {assert(result[j] == chars[j]);}
            else if j == at {assert(result[j] == cp);}
            else {assert(result[j] == chars[j-1]);}
        }
    }
}

spec fn running(slots:Seq<Slot>, n:nat, rows:Seq<u64>, used:usize, overflow:bool) -> bool {
    let parts = candidates(slots,n);
    &&& used == if parts.len() <= 165 {parts.len()} else {165nat}
    &&& overflow == (parts.len() > 165)
    &&& kept(parts).len() == used
    &&& represents(rows,kept(parts))
}

spec fn scratch(old: Seq<u32>, new: Seq<u32>, parts: Seq<u32>) -> bool {
    old.len() == new.len() && forall|i:int| 0 <= i < new.len() ==>
        #[trigger] new[i] == if i < kept(parts).len() { kept(parts)[i] } else {old[i]}
}

#[inline(always)]
fn fold_batch(batch:&Batch, chars:&mut [u32]) -> (result:Result<usize,TokenizerError>)
    ensures ({
        let parts = candidates(batch.0@,532);
        &&& scratch(old(chars)@,final(chars)@,parts)
        &&& result == (if parts.len() > 165 || parts.len() > final(chars).len() {
            Err(TokenizerError::ScratchTooSmall)
        } else {Ok(parts.len() as usize)})
    })
{
    let mut ordered = Ordered([0; 165]);
    let mut used = 0usize;
    let mut overflow = false;
    let mut i = 0usize;
    proof { reveal(insert_many); }
    while i < TEMPLATE_BYTES
        invariant i <= TEMPLATE_BYTES, running(batch.0@,4*i as nat,ordered.0@,used,overflow)
        decreases TEMPLATE_BYTES - i
    {
        let slot = &batch.0[i];
        let mut j = 0usize;
        while j < 4
            invariant i < TEMPLATE_BYTES, slot == &batch.0@[i as int], j <= 4,
                running(batch.0@,(4*i+j) as nat,ordered.0@,used,overflow)
            decreases 4-j
        {
            let cp = slot.parts[j];
            let active = (slot.scalar != byte_slots::INACTIVE) & (j < slot.length as usize);
            let ghost k = 4*i+j;
            let ghost before = ordered.0@;
            let ghost parts = candidates(batch.0@,k as nat);
            let ghost fits = used < 165;
            let (next, full) = fixed_order::part(&mut ordered.0, used, cp, combining(cp), active);
            proof {
                assert(k/4 == i && k%4 == j);
                assert(active == present(batch.0@,k));
                inserted(before,ordered.0@,kept(parts),cp,active && fits);
                if active {append_part(parts,cp);}
            }
            overflow |= full;
            used = next;
            j += 1;
        }
        i += 1;
    }
    let mut i = 0usize;
    while i < chars.len() && i < 165
        invariant i <= chars.len(), i <= 165, chars.len() == old(chars).len(),
            forall|k:int| 0 <= k < chars.len() ==> #[trigger] chars@[k] ==
                if k < i && k < used { ordered.0@[k] as u32 } else { old(chars)@[k] },
        decreases 165-i
    {
        let row = ordered.0[i];
        let mask = core::hint::black_box(0u32.wrapping_sub((i < used) as u32));
        let prev = chars[i];
        let out = prev ^ ((prev ^ row as u32) & mask);
        assert(mask == if i < used {u32::MAX} else {0});
        assert(out == if i < used {row as u32} else {prev}) by(bit_vector)
            requires out == prev ^ ((prev ^ row as u32) & mask), mask == if i < used {u32::MAX} else {0};
        chars[i] = out;
        i += 1;
    }
    if overflow || used > chars.len() { Err(TokenizerError::ScratchTooSmall) } else { Ok(used) }
}
}

#[cfg(verus_keep_ghost)]
use super::{slot_text, packed_scalar, packed_text, scanned};
#[cfg(verus_keep_ghost)]
use super::super::{decomposition_value, decompose_from};
#[cfg(verus_keep_ghost)]
use vstd::utf8;

verus! {
proof fn monotone(slots: Seq<Slot>, a: nat, b: nat)
    requires a <= b
    ensures candidates(slots,a).len() <= candidates(slots,b).len()
    decreases b - a
{
    if a < b { monotone(slots,a,(b-1) as nat); }
}

proof fn insertion_bounds(chars: Seq<u32>, cp:u32, n:nat)
    requires n <= chars.len()
    ensures 0 <= insertion_at(chars,cp,n as int) <= n
    decreases n
{
    reveal(insertion_at);
    if n > 0 { insertion_bounds(chars,cp,(n-1) as nat); }
}

proof fn inserted_length(initial: Seq<u32>, parts: Seq<u32>, n: nat)
    requires n <= parts.len()
    ensures insert_many(initial,parts,n).len() == initial.len() + n
    decreases n
{
    reveal(insert_many);
    if n > 0 {
        let prior = insert_many(initial,parts,(n-1) as nat);
        insertion_bounds(prior,parts[n-1],prior.len());
        inserted_length(initial,parts,(n-1) as nat);
    }
}

spec fn all(parts: Seq<u32>) -> Seq<u32> {
    insert_many(Seq::empty(),parts,parts.len())
}

proof fn join(before: Seq<u32>, parts: Seq<u32>, n:nat)
    requires n <= parts.len()
    ensures insert_many(Seq::empty(),before + parts,before.len()+n) ==
        insert_many(all(before),parts,n)
    decreases n
{
    reveal(insert_many);
    if n == 0 {
        assert(before.take(before.len() as int) =~= (before+parts).take(before.len() as int));
        same_prefix(before,before+parts,before.len());
    } else {
        join(before,parts,(n-1) as nat);
        assert((before+parts)[before.len()+n-1] == parts[n-1]);
    }
}

spec fn lane_parts(slot:Slot)->Seq<u32> {
    if slot.scalar == byte_slots::INACTIVE {Seq::empty()}
    else {slot.parts@.take(slot.length as int)}
}

proof fn group(slots:Seq<Slot>,i:int,j:nat)
    requires 0 <= i < slots.len(), j <= 4, scanned(slots[i])
    ensures ({
        let parts = lane_parts(slots[i]);
        candidates(slots,(4*i+j) as nat) == candidates(slots,(4*i) as nat)
            + parts.take(if j < parts.len() {j as int} else {parts.len() as int})
    })
    decreases j
{
    let parts = lane_parts(slots[i]);
    let before = candidates(slots,(4*i) as nat);
    if j == 0 { assert(before =~= before + parts.take(0)); }
    else {
        group(slots,i,(j-1) as nat);
        let k = 4*i + j - 1;
        assert(k/4 == i && k%4 == j-1);
        if j <= parts.len() {
            assert(parts[j-1] == slots[i].parts@[j-1]);
            assert((before + parts.take(j-1)).push(parts[j-1]) =~= before + parts.take(j as int));
        }
    }
}

proof fn model(slots: Seq<Slot>, i: int, cap: nat)
    requires slots.len() == 133, 0 <= i <= 133, candidates(slots,(4*i) as nat).len() <= cap,
        forall|j:int| 0 <= j < 133 ==> scanned(#[trigger] slots[j]),
        forall|j:int| 0 <= j < 133 && #[trigger] slots[j].scalar != byte_slots::INACTIVE ==>
            slots[j].scalar == (slots[j].scalar as char) as u32,
    ensures ({
        let prior = candidates(slots,(4*i) as nat);
        let total = candidates(slots,532);
        decompose_from(slot_text(slots,i),all(prior),cap) ==
            if total.len() > cap {Err(TokenizerError::ScratchTooSmall)} else {Ok(all(total))}
    })
    decreases 133-i
{
    reveal(decompose_from);
    if i < 133 {
        let prior = candidates(slots,(4*i) as nat);
        let slot = slots[i];
        let parts = lane_parts(slot);
        let next = candidates(slots,(4*i+4) as nat);
        group(slots,i,4);
        assert(parts.take(parts.len() as int) =~= parts);
        assert(next == prior + parts);
        join(prior,parts,parts.len());
        inserted_length(Seq::empty(),prior,prior.len());
        if next.len() <= cap {
            model(slots,i+1,cap);
        } else { monotone(slots,(4*i+4) as nat,532); }
        if slot.scalar == byte_slots::INACTIVE {
            reveal(insert_many);
        } else {
            let text = slot_text(slots,i);
            assert(text[0] == slot.scalar as char);
            assert(text.drop_first() =~= slot_text(slots,i+1));
            assert(decomposition_value(text[0] as u32) == Ok(parts));
        }
    }
}

#[inline(never)]
pub(crate) fn formatted(bytes: &[u8; TEMPLATE_BYTES + 3], length: usize, chars: &mut [u32])
    -> (result: Result<usize, TokenizerError>)
    requires decomposition_scan::schema(super::DECOMPOSITIONS@)
    ensures final(chars).len() == old(chars).len(),
        result matches Ok(n) ==> n <= 165 && n <= final(chars).len(),
        length <= TEMPLATE_BYTES && utf8::valid_utf8(bytes@.take(length as int)) ==> ({
            let text = utf8::decode_utf8(bytes@.take(length as int));
            let cap = if final(chars).len() < 165 {final(chars)@.len()} else {165nat};
            &&& match result {
                Ok(n) => n <= cap && decompose_from(text,Seq::empty(),cap) == Ok(final(chars)@.take(n as int)),
                Err(e) => e == TokenizerError::ScratchTooSmall && decompose_from(text,Seq::empty(),cap) == Err(e),
            }
            &&& decompose_from(text,Seq::empty(),165).is_ok() ==> match result {
                Ok(n) => decompose_from(text,Seq::empty(),final(chars)@.len()) == Ok(final(chars)@.take(n as int)),
                Err(e) => decompose_from(text,Seq::empty(),final(chars)@.len()) == Err(e),
            }
        })
{
    let mut batch = Batch([EMPTY; TEMPLATE_BYTES]);
    pack(bytes, length, &mut batch);
    let ghost packed = batch.0@;
    scan_all(&mut batch);
    let result = fold_batch(&batch,chars);
    proof {
        if length <= TEMPLATE_BYTES && utf8::valid_utf8(bytes@.take(length as int)) {
            let slots = batch.0@;
            assert forall|i:int| 0 <= i < 133 implies packed_scalar(bytes@,length,i,#[trigger] slots[i].scalar) by {
                assert(slots[i].scalar == packed[i].scalar);
            }
            packed_text(bytes@,length,slots);
            let cap = if chars.len() < 165 {chars@.len()} else {165nat};
            model(slots,0,cap);
            model(slots,0,165);
            model(slots,0,chars@.len());
            let total = candidates(slots,532);
            reveal(insert_many);
            if let Ok(n) = result {
                inserted_length(Seq::empty(),total,total.len());
                assert(kept(total) == all(total));
                assert(chars@.take(n as int) =~= all(total));
            }
        }
    }
    result
}
}
