use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub enum Kind {
    CancelExit, Remove, SurvivingReference, FinalReference, Allocate, BeginClear,
    ClearReturned, Write, OutsideAccess, Unknown, Other,
}

#[derive(Clone, Copy)]
pub struct Event {
    pub kind: Kind,
    pub epoch: u64,
    pub frame: u64,
    pub page: u64,
    pub batch: u64,
    pub lease: u64,
    pub recipient: u64,
    pub bytes: u64,
}

#[derive(Clone, Copy)]
pub struct Row {
    pub frame: u64,
    pub removed: usize,
    pub source: usize, // Removal supplying the selected singleton final-reference batch.
    pub last: usize,
    pub allocation: usize,
    pub clear: usize,
}

pub open spec fn lo(sp: u64) -> int { (sp as int - 11016) / 4096 }
pub open spec fn hi(sp: u64) -> int { (sp as int - 2849) / 4096 }

pub open spec fn shape(xs: Seq<Event>, sp: u64, owner: u64, to: u64,
                       c: usize, epoch: u64, rows: Seq<Row>) -> bool {
    11016 <= sp < 549755813888 && sp % 16 == 0 && owner != to
    && rows.len() == hi(sp) - lo(sp) + 1
    && c < xs.len() && xs[c as int].kind == Kind::CancelExit && xs[c as int].epoch == epoch
}

pub open spec fn order(r: Row, c: usize, length: nat) -> bool {
    c < r.removed && r.removed <= r.source && r.source < r.last
    && r.last < r.allocation && r.allocation < r.clear && r.clear < length
}

// Single events are descriptions of qualified constituent milestones. Each consumer
// checks frame, incarnation, scope and ordering against its own stopped input.
pub open spec fn chain(xs: Seq<Event>, sp: u64, page: int, epoch: u64, to: u64, r: Row) -> bool {
    let rm = xs[r.removed as int];
    let source = xs[r.source as int];
    let last = xs[r.last as int];
    let alloc = xs[r.allocation as int];
    let z = xs[r.clear as int];
    rm.kind == Kind::Remove && rm.epoch == epoch && rm.page == page && rm.frame == r.frame
    && source.kind == Kind::Remove && source.epoch == epoch && lo(sp) <= source.page <= hi(sp)
    && source.frame == r.frame
    && last.kind == Kind::FinalReference && last.epoch == epoch && last.frame == r.frame
    && last.batch == source.batch
    && alloc.kind == Kind::Allocate && alloc.epoch == epoch && alloc.frame == r.frame
    && alloc.recipient == to
    && z.kind == Kind::ClearReturned && z.epoch == epoch && z.frame == r.frame
    && z.lease == alloc.lease && z.recipient == to && z.bytes == 4096
}

// An observer cannot fill a gap by reporting a later successful event. Physical
// interference is checked across all logical epochs that refer to the same frame.
pub open spec fn allowed(e: Event, i: int, r: Row, batch: u64, page: int, epoch: u64) -> bool {
    e.kind != Kind::Unknown &&
    !(e.kind == Kind::Remove && e.epoch == epoch && e.page == page && e.frame != r.frame) &&
    (e.frame != r.frame || (
        e.kind != Kind::OutsideAccess
        && !(r.source < i < r.last && e.batch == batch &&
              (e.kind == Kind::SurvivingReference || e.kind == Kind::FinalReference))
        && !(r.source < i && e.kind == Kind::Allocate && i != r.allocation)
        && !(r.source < i && e.kind == Kind::FinalReference && i != r.last)
        && !(r.clear < i && e.kind == Kind::Write)
    ))
}

pub open spec fn row_ok(xs: Seq<Event>, sp: u64, page: int, epoch: u64, to: u64,
                        c: usize, r: Row) -> bool {
    order(r, c, xs.len()) && chain(xs, sp, page, epoch, to, r)
    && forall|i: int| 0 <= i < xs.len() ==> allowed(#[trigger] xs[i], i, r, xs[r.source as int].batch, page, epoch)
}

pub open spec fn candidate(xs: Seq<Event>, sp: u64, owner: u64, to: u64, c: usize,
                           epoch: u64, rows: Seq<Row>) -> bool {
    shape(xs, sp, owner, to, c, epoch, rows) &&
    forall|j: int| 0 <= j < rows.len() ==>
        row_ok(xs, sp, lo(sp) + j, epoch, to, c, #[trigger] rows[j])
}

fn check_row(xs: &[Event], sp: u64, page: u64, epoch: u64, to: u64,
             c: usize, r: Row) -> (ok: bool)
    requires sp >= 11016
    ensures ok == row_ok(xs@, sp, page as int, epoch, to, c, r)
{
    if !(c < r.removed && r.removed <= r.source && r.source < r.last
         && r.last < r.allocation && r.allocation < r.clear && r.clear < xs.len()) {
        return false;
    }
    let rm = xs[r.removed];
    let src = xs[r.source];
    let last = xs[r.last];
    let alloc = xs[r.allocation];
    let clear = xs[r.clear];
    if !(rm.kind == Kind::Remove && rm.epoch == epoch && rm.page == page && rm.frame == r.frame
         && src.kind == Kind::Remove && src.epoch == epoch && src.page >= (sp - 11016)/4096
         && src.page <= (sp - 2849)/4096 && src.frame == r.frame
         && last.kind == Kind::FinalReference && last.epoch == epoch && last.frame == r.frame
         && last.batch == src.batch
         && alloc.kind == Kind::Allocate && alloc.epoch == epoch && alloc.frame == r.frame
         && alloc.recipient == to
         && clear.kind == Kind::ClearReturned && clear.epoch == epoch && clear.frame == r.frame
         && clear.lease == alloc.lease && clear.recipient == to && clear.bytes == 4096) {
        return false;
    }
    let mut i = 0;
    while i < xs.len()
        invariant i <= xs.len(), order(r, c, xs@.len()),
            chain(xs@, sp, page as int, epoch, to, r), src.batch == xs@[r.source as int].batch,
            forall|h: int| 0 <= h < i ==> allowed(#[trigger] xs@[h], h, r, src.batch, page as int, epoch)
        decreases xs.len() - i
    {
        let e = xs[i];
        if e.kind == Kind::Unknown ||
            (e.kind == Kind::Remove && e.epoch == epoch && e.page == page && e.frame != r.frame) ||
            (e.frame == r.frame && (
            e.kind == Kind::OutsideAccess
            || (r.source < i && i < r.last && e.batch == src.batch &&
                (e.kind == Kind::SurvivingReference || e.kind == Kind::FinalReference))
            || (r.source < i && e.kind == Kind::Allocate && i != r.allocation)
            || (r.source < i && e.kind == Kind::FinalReference && i != r.last)
            || (r.clear < i && e.kind == Kind::Write)
        )) {
            assert(!allowed(xs@[i as int], i as int, r, src.batch, page as int, epoch));
            assert(!row_ok(xs@, sp, page as int, epoch, to, c, r)) by {
                if row_ok(xs@, sp, page as int, epoch, to, c, r) {
                    assert(allowed(xs@[i as int], i as int, r, src.batch, page as int, epoch));
                }
            }
            return false;
        }
        i += 1;
    }
    true
}

pub fn check(xs: &[Event], sp: u64, owner: u64, to: u64, c: usize,
             epoch: u64, rows: &[Row]) -> (ok: bool)
    ensures ok == candidate(xs@, sp, owner, to, c, epoch, rows@)
{
    if sp < 11016 || sp >= 549755813888 || sp % 16 != 0 || owner == to || c >= xs.len() {
        return false;
    }
    let first = (sp - 11016)/4096;
    let last = (sp - 2849)/4096;
    if rows.len() as u64 != last - first + 1 ||
        xs[c].kind != Kind::CancelExit || xs[c].epoch != epoch {
        return false;
    }
    let mut j = 0;
    while j < rows.len()
        invariant j <= rows.len(), rows.len() == last - first + 1, sp >= 11016,
            first == lo(sp), last == hi(sp), shape(xs@, sp, owner, to, c, epoch, rows@),
            forall|h: int| 0 <= h < j ==> row_ok(xs@, sp, lo(sp) + h, epoch, to, c, #[trigger] rows@[h])
        decreases rows.len() - j
    {
        if !check_row(xs, sp, first + j as u64, epoch, to, c, rows[j]) {
            assert(!row_ok(xs@, sp, lo(sp) + j, epoch, to, c, rows@[j as int]));
            return false;
        }
        j += 1;
    }
    true
}

// The certificate ranges over every intersected page, including a one-byte edge.
// The integer quotient is the actual VA page number, independent of the physical map.
pub proof fn covered_byte(xs: Seq<Event>, sp: u64, owner: u64, to: u64, c: usize,
                          epoch: u64, rows: Seq<Row>, byte: int)
    requires candidate(xs, sp, owner, to, c, epoch, rows),
             sp as int - 11016 <= byte < sp as int - 2848
    ensures 2 <= rows.len() <= 3,
        0 <= byte / 4096 - lo(sp) < rows.len(),
        row_ok(xs, sp, byte / 4096, epoch, to, c, rows[byte / 4096 - lo(sp)])
{
    let j = byte / 4096 - lo(sp);
    assert(0 <= j < rows.len());
    assert(row_ok(xs, sp, lo(sp) + j, epoch, to, c, rows[j]));
}

// Even perfect translation isolation cannot replace a missing completed clear.
pub proof fn hold_without_clear(xs: Seq<Event>, sp: u64, owner: u64, to: u64, c: usize,
                                epoch: u64, rows: Seq<Row>, byte: int, f: u64)
    requires sp as int - 11016 <= byte < sp as int - 2848,
        forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).kind == Kind::Remove
            && xs[i].epoch == epoch && xs[i].page == byte/4096 ==> xs[i].frame == f,
        forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).frame == f
            ==> xs[i].kind != Kind::ClearReturned
    ensures !candidate(xs,sp,owner,to,c,epoch,rows)
{
    if candidate(xs,sp,owner,to,c,epoch,rows) {
        covered_byte(xs,sp,owner,to,c,epoch,rows,byte);
        let r = rows[byte/4096-lo(sp)];
        assert(xs[r.removed as int].frame == f);
        assert(xs[r.clear as int].kind != Kind::ClearReturned);
    }
}
}
