use vstd::prelude::*;
use crate::{ledger,book,alias,replay};
use ledger::{Event,Kind,Row};
use replay::Pin;

verus! {

#[derive(Clone,Copy)]
pub struct Saved { pub frame:u64, pub generation:Option<usize> }
pub struct Enrollment<'a> {
    pub id:u64, pub owner:u64, pub sp:u64, pub opened:usize, pub retired:bool, pub saved:&'a [Saved],
}
pub open spec fn stamp(g:Option<usize>) -> Option<nat> {
    match g { None=>None, Some(i)=>Some(i as nat) }
}
pub open spec fn previous(xs:Seq<Event>,s:Saved,owner:u64,opened:usize,r:Row) -> bool {
    s.frame==r.frame && r.source<xs.len() && opened<=r.source &&
    (match s.generation {
        None=>true,
        Some(g)=>g<opened && xs[g as int].kind==Kind::Allocate && xs[g as int].frame==s.frame
                  && xs[g as int].recipient==owner,
    }) &&
    forall|i:int| 0<=i<r.source && book::newer(i,stamp(s.generation)) && (#[trigger] xs[i]).frame==s.frame
        ==> xs[i].kind!=Kind::Allocate && xs[i].kind!=Kind::FinalReference
}
fn check_previous(xs:&[Event],s:Saved,owner:u64,opened:usize,r:Row) -> (ok:bool)
    ensures ok==previous(xs@,s,owner,opened,r)
{
    if s.frame!=r.frame || r.source>=xs.len() || opened>r.source { return false; }
    let mut i=0;
    if let Some(g)=s.generation {
        if g>=opened || xs[g].kind!=Kind::Allocate || xs[g].frame!=s.frame ||
            xs[g].recipient!=owner {return false;}
        i=g+1;
    }
    while i<r.source
        invariant i<=r.source,r.source<xs.len(),
            forall|h:int| 0<=h<i && book::newer(h,stamp(s.generation)) && (#[trigger] xs@[h]).frame==s.frame
                ==> xs@[h].kind!=Kind::Allocate && xs@[h].kind!=Kind::FinalReference,
            s.generation.is_some() ==> s.generation.unwrap()<i
        decreases r.source-i
    {
        let e=xs[i];
        if e.frame==s.frame && (e.kind==Kind::Allocate || e.kind==Kind::FinalReference) {
            assert(!previous(xs@,s,owner,opened,r)) by {
                if previous(xs@,s,owner,opened,r) {assert(e.kind!=Kind::Allocate && e.kind!=Kind::FinalReference);}
            }
            return false;
        }
        i+=1;
    }
    true
}

pub open spec fn ready(xs:Seq<Event>,pins:Seq<Pin>,e:Enrollment,to:u64,c:usize,rs:Seq<Row>) -> bool {
    !e.retired && e.opened<=c && e.saved@.len()==rs.len()
    && replay::pin_free(pins,e.id,rs)
    && ledger::candidate(xs,e.sp,e.owner,to,c,e.id,rs)
    && forall|j:int| book::index(rs.len(),j) ==> previous(xs,e.saved@[j],e.owner,e.opened,#[trigger] rs[j])
}

// Reads only the supplied cut, enrolled inventory and current active pins. The
// reusable lease is checked by ledger::check; the allocation position is independent.
pub fn check(xs:&[Event],pins:&[Pin],e:Enrollment,to:u64,c:usize,rs:&[Row]) -> (ok:bool)
    ensures ok==ready(xs@,pins@,e,to,c,rs@)
{
    if e.retired || e.opened>c || e.saved.len()!=rs.len() || !replay::no_foreign_pin(pins,e.id,rs)
        || !ledger::check(xs,e.sp,e.owner,to,c,e.id,rs) {return false;}
    let mut j=0;
    while j<rs.len()
        invariant j<=rs.len(), e.saved.len()==rs.len(),
            forall|h:int| 0<=h<j ==> previous(xs@,e.saved@[h],e.owner,e.opened,#[trigger] rs@[h])
        decreases rs.len()-j
    {
        if !check_previous(xs,e.saved[j],e.owner,e.opened,rs[j]) {
            assert(!ready(xs@,pins@,e,to,c,rs@)) by {
                if ready(xs@,pins@,e,to,c,rs@) { assert(previous(xs@,e.saved@[j as int],e.owner,e.opened,rs@[j as int])); }
            }
            return false;
        }
        j+=1;
    }
    true
}
pub open spec fn view(b:book::Book,e:Enrollment) -> bool {
    b.epochs.contains_key(e.id) && {
        let ep=b.epochs[e.id];
        ep.owner==e.owner && ep.sp==e.sp && ep.retired==e.retired && ep.opened==e.opened
        && ep.claims.len()==e.saved@.len()
        && forall|j:int| book::index(ep.claims.len(),j) ==> {
            let s=#[trigger] e.saved@[j]; ep.claims[j].frame==s.frame && ep.claims[j].generation==stamp(s.generation)
        }
    }
}
// This correspondence keeps the architecture/platform conditions outside the
// executable candidate. Missing pins or an incorrect generation are not a valid view.
pub proof fn corresponds(b:book::Book,pins:Seq<Pin>,e:Enrollment,to:u64,c:usize,rs:Seq<Row>)
    requires book::sound(b),view(b,e),replay::complete(b,pins)
    ensures ready(alias::events(b.tape),pins,e,to,c,rs) == (
        ledger::candidate(alias::events(b.tape),e.sp,e.owner,to,c,e.id,rs)
        && book::matches_enrollment(b,e.id,c,rs) && book::foreign_clear(b,e.id,rs))
{
    let xs=alias::events(b.tape);
    let ep=b.epochs[e.id];
    replay::pin_correspondence(b,pins,e.id,rs);
    if ready(xs,pins,e,to,c,rs) {
        assert forall|j:int| book::index(rs.len(),j) implies (#[trigger] rs[j]).frame==ep.claims[j].frame
            && book::backed(b,e.id,j) && book::original_generation(b.tape,ep.opened,rs[j]) by {
            let r=rs[j]; let s=e.saved@[j];
            assert(previous(xs,s,e.owner,e.opened,r));
            assert(book::backed(b,e.id,j));
            assert forall|i:int| ep.opened<=i<r.source && i<b.tape.len() && (#[trigger] b.tape[i]).e.frame==r.frame
                implies b.tape[i].e.kind!=Kind::Allocate && b.tape[i].e.kind!=Kind::FinalReference by {
                assert(xs[i]==b.tape[i].e);
                assert(book::newer(i,stamp(s.generation)));
            }
        }
    }
    if ledger::candidate(xs,e.sp,e.owner,to,c,e.id,rs) && book::matches_enrollment(b,e.id,c,rs) {
        assert forall|j:int| book::index(rs.len(),j) implies previous(xs,e.saved@[j],e.owner,e.opened,#[trigger] rs[j]) by {
            let r=rs[j]; let s=e.saved@[j]; let h=ep.claims[j];
            assert(book::backed(b,e.id,j));
            assert(book::original_generation(b.tape,ep.opened,r));
            assert(ledger::row_ok(xs,e.sp,ledger::lo(e.sp)+j,e.id,to,c,r));
            assert(h.frame==s.frame && h.generation==stamp(s.generation));
            assert(book::recorded(b.tape,s.frame,b.cells[s.frame]));
            if let Some(g)=s.generation {assert(xs[g as int]==b.tape[g as int].e);}
            assert forall|i:int| 0<=i<r.source && book::newer(i,stamp(s.generation)) && (#[trigger] xs[i]).frame==s.frame
                implies xs[i].kind!=Kind::Allocate && xs[i].kind!=Kind::FinalReference by {
                assert(xs[i]==b.tape[i].e);
                if i<ep.opened {assert(book::no_prior_replacement(b.tape,s.frame,h.generation,ep.opened));}
            }
        }
    }
}

// A passing executable guard can be completed on an all-parked two-CPU model
// of its actual tape when it contains no architecture actions. Other access
// controls and hardware facts retain the same explicit scope as a native handoff.
pub proof fn quiet_witness(b:book::Book,pins:Seq<Pin>,e:Enrollment,to:u64,c:usize,rs:Seq<Row>,p:alias::Platform)
    requires book::sound(b),view(b,e),replay::complete(b,pins),
        ready(alias::events(b.tape),pins,e,to,c,rs),
        forall|i:int| 0<=i<b.tape.len() ==> (#[trigger] b.tape[i]).arch.is_none(),
        p.receipts_match_reached_events,p.inventory_and_translation_trace_complete,p.architecture_and_ordering_hold,
        p.other_vmid_privileged_and_dma_access_controlled,p.other_epoch_material_separately_disposed
    ensures exists|cx:Seq<alias::Context>| #[trigger] book::may_grant(b,e.id,to,c,rs,cx,p)
{
    corresponds(b,pins,e,to,c,rs);
    let cpu=crate::translations::Cpu{user:None,tlb:Set::empty(),invalidated:false};
    let ctx=alias::Context{m:crate::translations::Machine{cpus:seq![cpu,cpu],table:Map::empty()},old_asid:3};
    let contexts=Seq::new(rs.len(),|_:int| ctx);
    assert forall|j:int| 0<=j<rs.len() implies alias::alias_qualified(b.tape,#[trigger] rs[j],contexts[j]) by {
        let r=rs[j];
        assert(ledger::row_ok(alias::events(b.tape),e.sp,ledger::lo(e.sp)+j,e.id,to,c,r));
        let sub=b.tape.subrange(r.source as int,b.tape.len() as int);
        assert forall|i:int| 0<=i<sub.len() implies (#[trigger] sub[i]).arch.is_none() by {
            assert(sub[i]==b.tape[r.source+i]);
        }
        alias::silent_arch(sub);
        assert forall|i:int| crate::translations::eligible(ctx.m,i) implies ctx.m.cpus[i]==cpu by {
            assert(i==0 || i==1);
        }
        assert(crate::translations::initial(ctx.m,alias::watched(r,ctx)));
    }
    assert(book::may_grant(b,e.id,to,c,rs,contexts,p));
}
}
