use vstd::prelude::*;
use crate::ledger::*;
use crate::translations as t;

verus! {

// A common chronological tape couples the receipt milestone with translation activity.
// The architecture action in a slot follows that slot's milestone.
pub struct Slot { pub e: Event, pub arch: Option<t::Event> }
pub open spec fn events(tape: Seq<Slot>) -> Seq<Event> {
    tape.map_values(|x: Slot| x.e)
}
pub open spec fn architecture(tape: Seq<Slot>) -> Seq<t::Event> decreases tape.len() {
    if tape.len() == 0 { Seq::empty() } else {
        let pre = architecture(tape.drop_last());
        match tape.last().arch { Some(x) => pre.push(x), None => pre }
    }
}
pub struct Context { pub m: t::Machine, pub old_asid: nat }
pub open spec fn watched(r: Row, ctx: Context) -> t::Retired {
    t::Retired { old_asid: ctx.old_asid, frame: r.frame as nat, pages: Set::<nat>::range(0, 134217728) }
}
pub open spec fn later(tape: Seq<Slot>, r: Row) -> Seq<t::Event> {
    architecture(tape.subrange(r.source as int, tape.len() as int))
}
pub open spec fn alias_qualified(tape: Seq<Slot>, r: Row, ctx: Context) -> bool {
    t::initial(ctx.m, watched(r,ctx)) && t::legal(ctx.m, watched(r,ctx), later(tape,r))
}

// These are conditions for interpreting the decision outside this stage-1 model.
// A whole-epoch decision also needs an exhaustive manifest of other private storage.
pub struct Platform {
    pub receipts_match_reached_events: bool,
    pub inventory_and_translation_trace_complete: bool,
    pub architecture_and_ordering_hold: bool,
    pub other_vmid_privileged_and_dma_access_controlled: bool,
    pub other_epoch_material_separately_disposed: bool,
}
pub open spec fn authority(tape: Seq<Slot>, sp: u64, owner: u64, to: u64, c: usize,
                           epoch: u64, rows: Seq<Row>, ctx: Seq<Context>, p: Platform) -> bool {
    candidate(events(tape), sp, owner, to, c, epoch, rows)
    && ctx.len() == rows.len()
    && (forall|j:int| 0 <= j < rows.len() ==> alias_qualified(tape, #[trigger] rows[j], ctx[j]))
    && p.receipts_match_reached_events && p.inventory_and_translation_trace_complete
    && p.architecture_and_ordering_hold && p.other_vmid_privileged_and_dma_access_controlled
    && p.other_epoch_material_separately_disposed
}

pub proof fn authority_requires_platform(tape: Seq<Slot>, sp: u64, owner: u64, to: u64,
                                        c: usize, epoch: u64, rows: Seq<Row>,
                                        ctx: Seq<Context>, p: Platform)
    requires authority(tape,sp,owner,to,c,epoch,rows,ctx,p)
    ensures owner != to, candidate(events(tape),sp,owner,to,c,epoch,rows),
        p.receipts_match_reached_events, p.inventory_and_translation_trace_complete,
        p.architecture_and_ordering_hold, p.other_vmid_privileged_and_dma_access_controlled,
        p.other_epoch_material_separately_disposed
{}

pub proof fn release_at_cut(full: Seq<Slot>, stop: int, sp: u64, owner: u64, to: u64,
                           c: usize, epoch: u64, rows: Seq<Row>, ctx: Seq<Context>,
                           p: Platform, byte: int, n: int)
    requires 0 <= stop <= full.len(),
             authority(full.take(stop), sp, owner, to, c, epoch, rows, ctx, p),
             sp as int - 11016 <= byte < sp as int - 2848,
             0 <= n <= later(full.take(stop), rows[byte/4096 - lo(sp)]).len()
    ensures ({
        let tape = full.take(stop);
        let r = rows[byte/4096 - lo(sp)];
        let cx = ctx[byte/4096 - lo(sp)];
        let e = events(tape);
        let m = t::run(cx.m, later(tape,r).take(n));
        2 <= rows.len() <= 3 && order(r,c,stop as nat)
        && full[c as int].e.kind == Kind::CancelExit && full[c as int].e.epoch == epoch
        && full[r.removed as int].e.frame == r.frame && full[r.removed as int].e.page == byte/4096
        && full[r.source as int].e.frame == r.frame && full[r.source as int].e.batch == full[r.last as int].e.batch
        && full[r.last as int].e.kind == Kind::FinalReference && full[r.last as int].e.frame == r.frame
        && full[r.allocation as int].e.kind == Kind::Allocate && full[r.allocation as int].e.frame == r.frame
        && full[r.clear as int].e.kind == Kind::ClearReturned && full[r.clear as int].e.frame == r.frame
        && full[r.clear as int].e.lease == full[r.allocation as int].e.lease
        && full[r.clear as int].e.recipient == to && full[r.clear as int].e.bytes == 4096
        && (forall|i:int| 0<=i<stop ==> allowed(#[trigger] e[i], i, r, e[r.source as int].batch, byte/4096, epoch))
        && (forall|i:int| 0<=i<stop && (#[trigger] e[i]).kind == Kind::Remove && e[i].epoch == epoch
                && e[i].page == byte/4096 ==> e[i].frame == r.frame)
        && (forall|i:int,va:nat| t::eligible(cx.m,i) && va < 134217728 ==> !#[trigger] t::can_translate(m,i,va,r.frame as nat))
    })
{
    let tape = full.take(stop);
    let j = byte/4096-lo(sp);
    let r = rows[j];
    let cx = ctx[j];
    covered_byte(events(tape),sp,owner,to,c,epoch,rows,byte);
    assert(alias_qualified(tape, r, cx));
    vstd::set_lib::range_set_properties::<nat>(0,134217728);
    t::all_cpus_after_stop(cx.m, watched(r,cx), later(tape,r), n);
    assert forall|i:int,va:nat| t::eligible(cx.m,i) && va < 134217728 implies
        !#[trigger] t::can_translate(t::run(cx.m,later(tape,r).take(n)),i,va,r.frame as nat) by {
        assert(watched(r,cx).pages.contains(va));
        t::read_at_any_prefix(cx.m, watched(r,cx), later(tape,r), n, i, va);
    }
}

pub proof fn silent_arch(tape: Seq<Slot>)
    requires forall|i:int| 0 <= i < tape.len() ==> (#[trigger] tape[i]).arch.is_none()
    ensures architecture(tape).len() == 0
    decreases tape.len()
{
    if tape.len() != 0 {
        assert forall|i:int| 0 <= i < tape.drop_last().len() implies
            (#[trigger] tape.drop_last()[i]).arch.is_none() by {
            assert(tape.drop_last()[i] == tape[i]);
        }
        silent_arch(tape.drop_last());
        assert(tape[tape.len()-1].arch.is_none());
    }
}

// Every executable positive candidate has at least one admissible pair of real
// model CPUs and a finite all-user-VA inventory. This is a model witness.
pub proof fn parked_witness(xs: Seq<Event>, sp: u64, owner: u64, to: u64, c: usize,
                            epoch: u64, rows: Seq<Row>, p: Platform)
    requires candidate(xs,sp,owner,to,c,epoch,rows), p.receipts_match_reached_events,
        p.inventory_and_translation_trace_complete, p.architecture_and_ordering_hold,
        p.other_vmid_privileged_and_dma_access_controlled, p.other_epoch_material_separately_disposed
    ensures exists|tape:Seq<Slot>, ctx:Seq<Context>|
        events(tape) == xs && #[trigger] authority(tape,sp,owner,to,c,epoch,rows,ctx,p)
{
    let tape = xs.map_values(|e:Event| Slot{ e, arch: None });
    assert(events(tape) =~= xs);
    let cpu = t::Cpu{user:None, tlb:Set::empty(), invalidated:false};
    let cx = Context{ m:t::Machine{cpus:seq![cpu,cpu],table:Map::empty()},old_asid:3 };
    let contexts = Seq::new(rows.len(), |i:int| cx);
    assert forall|j:int| 0 <= j < rows.len() implies alias_qualified(tape,#[trigger] rows[j],contexts[j]) by {
        let row = rows[j];
        assert(row_ok(xs,sp,lo(sp)+j,epoch,to,c,row));
        let sub = tape.subrange(row.source as int,tape.len() as int);
        assert forall|h:int| 0<=h<sub.len() implies (#[trigger] sub[h]).arch.is_none() by {
            assert(sub[h] == tape[row.source+h]);
        }
        silent_arch(sub);
        assert forall|i:int| t::eligible(cx.m,i) implies cx.m.cpus[i] == cpu by {
            assert(i==0 || i==1);
        }
        assert(t::initial(cx.m,watched(row,cx)));
    }
    assert(authority(tape,sp,owner,to,c,epoch,rows,contexts,p));
}
}
