//! Stable canonical insertion over a public 165-record buffer.
use vstd::prelude::*;

verus! {
// Cache the combining class in the upper half of each record.
pub(super) open spec fn position(rows: Seq<u64>, n: nat, cc: u32) -> int
    recommends n <= rows.len()
    decreases n,
{
    if n == 0 { 0 }
    else if cc == 0 || (rows[n-1] >> 32) <= cc as u64 { n as int }
    else { position(rows, (n-1) as nat, cc) }
}

#[inline(always)]
fn select(test: bool, yes: u64, no: u64) -> (out: u64)
    ensures out == if test { yes } else { no },
{
    let mask = core::hint::black_box(0u64.wrapping_sub(test as u64));
    assert(mask == if test {u64::MAX} else {0u64});
    let out = no ^ ((yes ^ no) & mask);
    assert(out == if test {yes} else {no}) by(bit_vector)
        requires out == no ^ ((yes ^ no) & mask), mask == if test {u64::MAX} else {0u64};
    out
}

#[inline(always)]
pub(super) fn record(cp: u32, cc: u32) -> (out: u64)
    ensures out as u32 == cp, (out >> 32) == cc as u64, out == ((cc as u64) << 32) | cp as u64,
{
    let out = ((cc as u64) << 32) | cp as u64;
    assert(out as u32 == cp && (out >> 32) == cc as u64) by(bit_vector)
        requires out == ((cc as u64) << 32) | cp as u64;
    out
}

#[inline(never)]
pub(super) fn insert(rows: &mut [u64;165], used: usize, record: u64, active: bool)
    requires used <= 165, active ==> used < 165,
    ensures ({
        let at = position(old(rows)@, used as nat, (record >> 32) as u32);
        &&& 0 <= at <= used
        &&& forall|j:int| 0<=j<165 ==> #[trigger] final(rows)@[j] ==
            if active && j==at {record}
            else if active && at<j<=used {old(rows)@[j-1]}
            else {old(rows)@[j]}
    }),
{
    let cc = (record >> 32) as u32;
    let mut at = 0u64;
    let mut i = 0usize;
    while i < 165
        invariant i<=165, used<=165, at<=i, at<=used,
            at == position(rows@, if i<used {i as nat} else {used as nat}, cc),
        decreases 165-i,
    {
        let boundary = (cc == 0) | ((rows[i] >> 32) <= cc as u64);
        at = select((i < used) & boundary, (i+1) as u64, at);
        i += 1;
    }
    let ghost before = rows@;
    let mut previous = 0u64;
    i = 0;
    while i < 165
        invariant i<=165, 0<=at<=used<=165, i>0 ==> previous==before[i-1],
            forall|j:int| i<=j<165 ==> #[trigger] rows@[j]==before[j],
            forall|j:int| 0<=j<i ==> #[trigger] rows@[j]==
                if active && j==at {record}
                else if active && at<j<=used {before[j-1]}
                else {before[j]},
        decreases 165-i,
    {
        let old_value = rows[i];
        let shifted = select(active & (at < i as u64) & (i <= used), previous, old_value);
        rows[i] = select(active & (at == i as u64), record, shifted);
        previous = old_value;
        i += 1;
    }
}

#[inline(always)]
pub(super) fn part(rows: &mut [u64;165], used: usize, cp: u32, cc: u32, present: bool)
    -> (result: (usize, bool))
    requires used<=165,
    ensures result.0 == if present && used<165 {used+1} else {used as int},
        result.1 == (present && used==165),
        ({
            let at=position(old(rows)@,used as nat,cc);
            let active=present && used<165;
            &&& 0<=at<=used
            &&& forall|j:int| 0<=j<165 ==> #[trigger] final(rows)@[j] ==
                if active && j==at { ((cc as u64)<<32) | cp as u64 }
                else if active && at<j<=used {old(rows)@[j-1]}
                else {old(rows)@[j]}
        }),
{
    let fits=used<165;
    let active=present & fits;
    let encoded=record(cp,cc);
    insert(rows,used,encoded,active);
    (used+active as usize,present & !fits)
}

}
