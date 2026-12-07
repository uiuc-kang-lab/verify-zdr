use crate::ledger;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy)]
pub struct Origin {
    pub page: u64,
    pub pfn: u64,
    pub allocation: usize,
}

#[derive(Clone, Copy)]
pub struct Progress {
    pub pfn: u64,
    pub allocation: usize,
    pub owner: u64,
    pub exclusive: bool,
    pub block: u16,
    pub completed: u16,
}

#[derive(Clone, Copy)]
pub struct Page {
    pub origin: Origin,
    pub report: Progress,
}

pub open spec fn valid_sp(sp: u64) -> bool {
    11016 <= sp < 549755813888 && sp % 16 == 0
}

pub open spec fn actual_width(w: u16) -> bool {
    w == 4 || w == 8 || w == 16 || w == 32 || w == 64 || w == 128
    || w == 256 || w == 512 || w == 1024 || w == 2048
}

pub open spec fn extent(z: Progress) -> int { z.block as int * z.completed as int }

pub open spec fn eligible(p: Page, page: int, owner: u64) -> bool {
    p.origin.page == page && p.report.pfn == p.origin.pfn
    && p.report.allocation == p.origin.allocation && p.report.owner == owner
    && p.report.exclusive && actual_width(p.report.block) && extent(p.report) <= 4096
}

pub open spec fn prefix(p: Page, page: int, owner: u64) -> int {
    if eligible(p,page,owner) { extent(p.report) } else { 0 }
}

pub open spec fn first(sp: u64) -> int { sp as int - 11016 }
pub open spec fn end(sp: u64) -> int { sp as int - 2848 }
pub open spec fn floor(sp: u64) -> int { first(sp) / 4096 }
pub open spec fn ceiling(sp: u64) -> int { (end(sp) - 1) / 4096 }

pub open spec fn low(sp: u64, page: int) -> int {
    if first(sp) > page*4096 { first(sp) - page*4096 } else { 0 }
}
pub open spec fn high(sp: u64, page: int) -> int {
    if end(sp) < (page + 1)*4096 { end(sp) - page*4096 } else { 4096 }
}
pub open spec fn credits(sp: u64, pages: Seq<Page>, owner: u64, address: int) -> bool {
    let page = address / 4096;
    let i = page - floor(sp);
    first(sp) <= address < end(sp) && 0 <= i < pages.len()
    && address % 4096 < prefix(pages[i],page,owner)
}

pub open spec fn full(sp: u64, pages: Seq<Page>, owner: u64) -> bool {
    pages.len() == ceiling(sp) - floor(sp) + 1 &&
    forall|i:int| 0 <= i < pages.len() ==>
        high(sp, floor(sp)+i) <= prefix(#[trigger] pages[i],floor(sp)+i,owner)
}

pub open spec fn clipped(sp: u64, page: int, bound: int) -> int {
    let right = if bound < high(sp,page) { bound } else { high(sp,page) };
    if right > low(sp,page) { right - low(sp,page) } else { 0 }
}

pub proof fn frame_slice(sp: u64, page: int)
    requires valid_sp(sp), floor(sp) <= page <= ceiling(sp)
    ensures 0 <= low(sp,page) < high(sp,page) <= 4096,
        first(sp) <= page*4096 + high(sp,page)-1 < end(sp),
        (page*4096 + high(sp,page)-1)/4096 == page,
        (page*4096 + high(sp,page)-1)%4096 == high(sp,page)-1,
        2 <= ceiling(sp)-floor(sp)+1 <= 3
{
}

pub proof fn exact_full(sp: u64, pages: Seq<Page>, owner: u64)
    requires valid_sp(sp), pages.len() == ceiling(sp)-floor(sp)+1
    ensures full(sp,pages,owner) <==>
        forall|a:int| first(sp) <= a < end(sp) ==> #[trigger] credits(sp,pages,owner,a)
{
    if full(sp,pages,owner) {
        assert forall|a:int| first(sp) <= a < end(sp) implies #[trigger] credits(sp,pages,owner,a) by {
            let i = a/4096 - floor(sp);
            assert(0 <= i < pages.len());
            assert(high(sp,a/4096) <= prefix(pages[i],a/4096,owner));
        }
    } else if forall|a:int| first(sp) <= a < end(sp) ==> #[trigger] credits(sp,pages,owner,a) {
        assert forall|i:int| 0 <= i < pages.len() implies
            high(sp,floor(sp)+i) <= prefix(#[trigger] pages[i],floor(sp)+i,owner) by {
            let page = floor(sp)+i;
            frame_slice(sp,page);
            let last = page*4096 + high(sp,page)-1;
            assert(credits(sp,pages,owner,last));
        }
    }
}

// A qualified per-frame progress observation promises zeroes at the current cut
// for completed blocks only. The storage and exclusive-custody interpretation
// of these observations belongs to the caller.
pub open spec fn per_frame_zero(pages: Seq<Page>, owner: u64,
        bytes: spec_fn(u64, usize, int) -> u8) -> bool {
    forall|i:int, offset:int| 0 <= i < pages.len() &&
        0 <= offset < prefix(pages[i],pages[i].origin.page as int,owner)
        ==> #[trigger] bytes(pages[i].origin.pfn,pages[i].origin.allocation,offset) == 0
}

pub proof fn zero_at(sp: u64, pages: Seq<Page>, owner: u64, address: int,
        bytes: spec_fn(u64, usize, int) -> u8)
    requires valid_sp(sp), per_frame_zero(pages,owner,bytes), credits(sp,pages,owner,address)
    ensures ({
        let p = pages[address/4096-floor(sp)].origin;
        bytes(p.pfn,p.allocation,address%4096) == 0
    })
{
    let i = address/4096-floor(sp);
    assert(eligible(pages[i],address/4096,owner));
    assert(0 <= address%4096 < prefix(pages[i],pages[i].origin.page as int,owner));
}

pub proof fn entire_interval_zero(sp: u64, pages: Seq<Page>, owner: u64,
        bytes: spec_fn(u64, usize, int) -> u8)
    requires valid_sp(sp), full(sp,pages,owner), per_frame_zero(pages,owner,bytes)
    ensures forall|a:int| first(sp) <= a < end(sp) ==> ({
        let p = #[trigger] pages[a/4096-floor(sp)].origin;
        bytes(p.pfn,p.allocation,a%4096) == 0
    })
{
    exact_full(sp,pages,owner);
    assert forall|a:int| first(sp)<=a<end(sp) implies ({
        let p = #[trigger] pages[a/4096-floor(sp)].origin;
        bytes(p.pfn,p.allocation,a%4096) == 0
    }) by { zero_at(sp,pages,owner,a,bytes); }
}

// Import the original retirement checker, including its cancellation, final
// reference, compatible allocator generation and completed 4096-byte clear.
// The cut-scoped ownership/observation bridge is intentionally explicit.
pub proof fn from_retirement(xs:Seq<ledger::Event>, sp:u64, owner:u64, to:u64,
                             c:usize, epoch:u64, rows:Seq<ledger::Row>, pages:Seq<Page>)
    requires ledger::candidate(xs,sp,owner,to,c,epoch,rows), rows.len()==pages.len(),
        forall|i:int| 0 <= i < rows.len() ==> ({
            let r = #[trigger] rows[i]; let p = pages[i];
            eligible(p,floor(sp)+i,to) && p.origin.pfn == r.frame
            && p.origin.allocation == r.allocation && extent(p.report) == xs[r.clear as int].bytes
        })
    ensures full(sp,pages,to)
{
    assert forall|i:int| 0 <= i < pages.len() implies
        high(sp,floor(sp)+i) <= prefix(#[trigger] pages[i],floor(sp)+i,to) by {
        let r = rows[i];
        assert(ledger::row_ok(xs,sp,ledger::lo(sp)+i,epoch,to,c,r));
        assert(xs[r.clear as int].bytes == 4096);
        assert(eligible(pages[i],floor(sp)+i,to));
    }
}

fn trusted_prefix(p: Page, page: u64, owner: u64) -> (n: u32)
    ensures n == prefix(p,page as int,owner)
{
    let z = p.report;
    let width = z.block;
    assert(width as int * z.completed as int <= 4294967295) by(nonlinear_arith)
        requires width <= 65535, z.completed <= 65535;
    let count = width as u32 * z.completed as u32;
    if p.origin.page == page && z.pfn == p.origin.pfn && z.allocation == p.origin.allocation
        && z.owner == owner && z.exclusive && matches!(width, 4|8|16|32|64|128|256|512|1024|2048)
        && count <= 4096 { count } else { 0 }
}

// Return exact certified bytes in one page's intersection and how many retired
// bytes occupy that page. Taking the sum counts virtual interval bytes, even if
// two virtual pages originally resolved to the same physical frame.
pub fn piece(sp:u64, i:u64, p:Page, owner:u64) -> (out:(u64,u64))
    requires valid_sp(sp), floor(sp)+i <= ceiling(sp)
    ensures out.0 == clipped(sp,floor(sp)+i,prefix(p,floor(sp)+i,owner)),
        out.1 == high(sp,floor(sp)+i)-low(sp,floor(sp)+i),
        out.0 <= out.1, out.1 > 0,
        (out.0 == out.1) == (high(sp,floor(sp)+i) <= prefix(p,floor(sp)+i,owner))
{
    let start = sp-11016;
    let stop = sp-2848;
    let page = start/4096+i;
    proof { frame_slice(sp,page as int); }
    let base = 4096*page;
    let lo = start.saturating_sub(base);
    let hi = core::cmp::min(stop-base,4096);
    let reachable = core::cmp::min(hi,trusted_prefix(p,page,owner) as u64);
    (reachable.saturating_sub(lo),hi-lo)
}

pub open spec fn weight(sp:u64,pages:Seq<Page>,owner:u64,n:nat) -> int
    decreases n
{
    if n == 0 { 0 } else {
        let i = n as int-1;
        weight(sp,pages,owner,(n-1) as nat)
        + clipped(sp,floor(sp)+i,prefix(pages[i],floor(sp)+i,owner))
    }
}

// An absent or incorrectly sized inventory has no count. A valid but
// unqualified frame contributes zero bytes. Each edge is clipped to the
// archived allocation, so bytes outside it never make a positive contribution.
pub fn coverage(sp:u64,pages:&[Page],owner:u64) -> (out:Option<u64>)
    ensures out.is_some() == (valid_sp(sp) && pages.len() == ceiling(sp)-floor(sp)+1),
        out.is_some() ==> out.unwrap() == weight(sp,pages@,owner,pages@.len()),
        out.is_some() ==> out.unwrap() <= 8168,
        out.is_some() ==> ((out.unwrap()==8168) == full(sp,pages@,owner))
{
    if sp < 11016 || sp >= 549755813888 || sp%16 != 0 { return None; }
    let first = (sp-11016)/4096;
    let last = (sp-2849)/4096;
    if pages.len() != (last-first+1) as usize { return None; }
    proof { frame_slice(sp, first as int); }
    let mut i=0usize;
    let mut count=0u64;
    let mut width=0u64;
    while i < pages.len()
        invariant i<=pages.len()<=3, valid_sp(sp), pages.len()==ceiling(sp)-floor(sp)+1,
            count==weight(sp,pages@,owner,i as nat), count<=width<=8168,
            i == 0 ==> width == 0,
            0 < i < pages.len() ==> width == (floor(sp)+i)*4096 - crate::interval::first(sp),
            i == pages.len() ==> width == 8168,
            (count == width) == (forall|j:int| 0 <= j < i ==>
                high(sp,floor(sp)+j) <= prefix(#[trigger] pages@[j],floor(sp)+j,owner))
        decreases pages.len()-i
    {
        let (covered, occupied)=piece(sp,i as u64,pages[i],owner);
        proof {
            frame_slice(sp,floor(sp)+i);
            assert(weight(sp,pages@,owner,(i+1) as nat) == count + covered);
            if covered == occupied && count == width {
                assert forall|j:int| 0 <= j <= i implies
                    high(sp,floor(sp)+j) <= prefix(#[trigger] pages@[j],floor(sp)+j,owner) by {
                    if j < i { assert(high(sp,floor(sp)+j) <= prefix(pages@[j],floor(sp)+j,owner)); }
                }
            }
            if count < width {
                let j = choose|j:int| 0 <= j < i &&
                    high(sp,floor(sp)+j) > prefix(#[trigger] pages@[j],floor(sp)+j,owner);
                assert(j < i+1);
            }
        }
        count += covered;
        width += occupied;
        i += 1;
    }
    Some(count)
}

}
