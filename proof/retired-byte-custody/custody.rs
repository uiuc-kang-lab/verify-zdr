use crate::{alias, book, interval, ledger};
use crate::interval::{Origin, Page, Progress};
use crate::ledger::{Event, Kind, Row};
use vstd::prelude::*;

verus! {

// A byte of physical memory is indexed by time, PFN and byte offset. An
// allocation generation is authorization metadata, not an index into memory.
pub type Memory = spec_fn(int,u64,int) -> u8;

pub open spec fn quiet(e: Event, f: u64) -> bool {
    e.kind != Kind::Unknown && (e.frame != f ||
        (e.kind != Kind::Allocate && e.kind != Kind::FinalReference &&
         e.kind != Kind::Write && e.kind != Kind::OutsideAccess))
}
pub open spec fn stable(xs: Seq<Event>, start:int, stop:int, f:u64) -> bool {
    forall|i:int| start <= i < stop ==> quiet(#[trigger] xs[i],f)
}

// A qualified full clear zeroes each actual frame byte. A classified unrelated
// or metadata event may leave a byte unchanged or clear it. A reported write,
// reuse, final release, outside access or an unknown event carries no such law.
pub open spec fn effect(e:Event, before:u8, after:u8, frame:u64) -> bool {
    (e.frame == frame && e.kind == Kind::ClearReturned && e.bytes == 4096 ==> after == 0) &&
    (quiet(e,frame) ==> after == before || after == 0)
}
pub open spec fn faithful(xs:Seq<Event>, mem:Memory) -> bool {
    forall|i:int,f:u64,o:int| 0 <= i < xs.len() && 0 <= o < 4096 ==>
        #[trigger] effect(xs[i],mem(i,f,o),mem(i+1,f,o),f)
}

pub proof fn carry(xs:Seq<Event>, mem:Memory, f:u64, o:int, start:int, stop:int)
    requires faithful(xs,mem), 0<=o<4096, 0<=start<=stop<=xs.len(),
             stable(xs,start,stop,f), mem(start,f,o)==0
    ensures mem(stop,f,o)==0
    decreases stop-start
{
    if start < stop {
        carry(xs,mem,f,o,start,stop-1);
        assert(quiet(xs[stop-1],f));
        let i=stop-1;
        assert(effect(xs[i],mem(i,f,o),mem(i+1,f,o),f));
    }
}

pub open spec fn renewed(p:Page, keep:bool) -> Page {
    Page{ origin:p.origin, report:Progress{exclusive:p.report.exclusive && keep, ..p.report} }
}
pub open spec fn refresh(xs:Seq<Event>,pages:Seq<Page>,start:int,stop:int) -> Seq<Page> {
    Seq::new(pages.len(), |i:int| renewed(pages[i],stable(xs,start,stop,pages[i].origin.pfn)))
}
pub open spec fn view(mem:Memory,cut:int) -> spec_fn(u64,usize,int)->u8 {
    |pfn:u64,_allocation:usize,offset:int| mem(cut,pfn,offset)
}

// An input report's ownership must be framed over quiet events as well as
// its data: the native tape must include all events that end exclusive custody.
// The digest or a reused numeric lease alone cannot establish this premise.
pub proof fn retained(xs:Seq<Event>, mem:Memory, pages:Seq<Page>, owner:u64, start:int, stop:int)
    requires 0<=start<=stop<=xs.len(), faithful(xs,mem),
             interval::per_frame_zero(pages,owner,view(mem,start))
    ensures interval::per_frame_zero(refresh(xs,pages,start,stop),owner,view(mem,stop))
{
    let after=refresh(xs,pages,start,stop);
    assert forall|i:int,o:int| 0<=i<after.len() &&
        0<=o<interval::prefix(after[i],after[i].origin.page as int,owner)
        implies #[trigger] view(mem,stop)(after[i].origin.pfn,after[i].origin.allocation,o)==0 by {
        let p=pages[i];
        assert(after[i]==renewed(p,stable(xs,start,stop,p.origin.pfn)));
        assert(interval::eligible(after[i],after[i].origin.page as int,owner));
        assert(interval::prefix(after[i],p.origin.page as int,owner) ==
            interval::prefix(p,p.origin.page as int,owner));
        assert(view(mem,start)(p.origin.pfn,p.origin.allocation,o)==0);
        carry(xs,mem,p.origin.pfn,o,start,stop);
    }
}

pub proof fn at_later_cut(xs:Seq<Event>,mem:Memory,sp:u64,pages:Seq<Page>,owner:u64,
                          start:int,stop:int,addr:int)
    requires interval::valid_sp(sp), 0<=start<=stop<=xs.len(), faithful(xs,mem),
        interval::per_frame_zero(pages,owner,view(mem,start)),
        interval::credits(sp,refresh(xs,pages,start,stop),owner,addr)
    ensures ({
        let i=addr/4096-interval::floor(sp); let p=pages[i];
        mem(stop,p.origin.pfn,addr%4096)==0 && interval::credits(sp,pages,owner,addr) &&
            stable(xs,start,stop,p.origin.pfn)
    })
{
    let after=refresh(xs,pages,start,stop);
    let i=addr/4096-interval::floor(sp);
    assert(after[i]==renewed(pages[i],stable(xs,start,stop,pages[i].origin.pfn)));
    assert(interval::eligible(after[i],addr/4096,owner));
    retained(xs,mem,pages,owner,start,stop);
    interval::zero_at(sp,after,owner,addr,view(mem,stop));
}

// An observation of a complete clear authenticates 4096 bytes. Represent its
// extent in the accounting API's four-byte units. No hardware block size is
// inferred from this representation.
pub open spec fn completed(sp:u64,to:u64,rs:Seq<Row>) -> Seq<Page> {
    Seq::new(rs.len(), |i:int| Page {
        origin: Origin{page:(interval::floor(sp)+i) as u64,
                       pfn:rs[i].frame,allocation:rs[i].allocation},
        report: Progress{pfn:rs[i].frame,allocation:rs[i].allocation,owner:to,
                         exclusive:true,block:4,completed:1024}
    })
}

pub proof fn at_clear_and_after(xs:Seq<Event>,mem:Memory,sp:u64,id:u64,to:u64,c:usize,
                                page:int,r:Row,offset:int,stop:int)
    requires faithful(xs,mem),ledger::row_ok(xs,sp,page,id,to,c,r),
        0<=offset<4096, r.clear < stop <= xs.len()
    ensures mem(stop,r.frame,offset)==0
{
    assert(xs[r.clear as int].kind==Kind::ClearReturned && xs[r.clear as int].bytes==4096);
    assert(effect(xs[r.clear as int],mem(r.clear as int,r.frame,offset),
        mem(r.clear+1,r.frame,offset),r.frame));
    assert forall|i:int| r.clear < i < stop implies quiet(#[trigger] xs[i],r.frame) by {
        assert(ledger::allowed(xs[i],i,r,xs[r.source as int].batch,page,id));
    }
    carry(xs,mem,r.frame,offset,r.clear+1,stop);
}

// At a real book grant the report is derived from that book, not supplied as
// a pre-established zero or exclusive snapshot at the final cut.
pub proof fn grant_snapshot(b:book::Book,id:u64,to:u64,c:usize,rs:Seq<Row>,
        ctx:Seq<alias::Context>,platform:alias::Platform,mem:Memory)
    requires book::may_grant(b,id,to,c,rs,ctx,platform), faithful(alias::events(b.tape),mem)
    ensures ({
        let sp=b.epochs[id].sp; let pages=completed(sp,to,rs);
        interval::valid_sp(sp) && interval::full(sp,pages,to) &&
        interval::per_frame_zero(pages,to,view(mem,b.tape.len() as int)) &&
        book::foreign_clear(b,id,rs) &&
        forall|i:int| 0<=i<rs.len() ==> ({
            let p=#[trigger] pages[i]; let post=book::grant(b,id,to,rs);
            post.cells.contains_key(p.origin.pfn) && post.cells[p.origin.pfn].owner==to &&
            post.cells[p.origin.pfn].generation==Some(p.origin.allocation as nat)
        })
    })
{
    let xs=alias::events(b.tape);
    let ep=b.epochs[id];
    let pages=completed(ep.sp,to,rs);
    assert(ledger::candidate(xs,ep.sp,ep.owner,to,c,id,rs));
    assert forall|i:int| 0<=i<rs.len() implies ({
        let r=#[trigger] rs[i]; let p=pages[i]; interval::eligible(p,interval::floor(ep.sp)+i,to)
        && p.origin.pfn==r.frame && p.origin.allocation==r.allocation
        && interval::extent(p.report)==xs[r.clear as int].bytes
    }) by {
        assert(ledger::row_ok(xs,ep.sp,ledger::lo(ep.sp)+i,id,to,c,rs[i]));
    }
    interval::from_retirement(xs,ep.sp,ep.owner,to,c,id,rs,pages);
    let stop=xs.len() as int;
    assert forall|i:int,o:int| 0<=i<pages.len() &&
        0<=o<interval::prefix(pages[i],pages[i].origin.page as int,to) implies
        #[trigger] view(mem,stop)(pages[i].origin.pfn,pages[i].origin.allocation,o)==0 by {
        assert(ledger::row_ok(xs,ep.sp,ledger::lo(ep.sp)+i,id,to,c,rs[i]));
        at_clear_and_after(xs,mem,ep.sp,id,to,c,ledger::lo(ep.sp)+i,rs[i],o,stop);
    }
    assert forall|i:int| 0<=i<rs.len() implies ({
        let p=#[trigger] pages[i]; let post=book::grant(b,id,to,rs);
        post.cells.contains_key(p.origin.pfn) && post.cells[p.origin.pfn].owner==to &&
        post.cells[p.origin.pfn].generation==Some(p.origin.allocation as nat)
    }) by { book::granted_cell(b,id,to,c,rs,ctx,platform,i); }
}

pub proof fn grant_interval_zero(b:book::Book,id:u64,to:u64,c:usize,rs:Seq<Row>,
        ctx:Seq<alias::Context>,p:alias::Platform,mem:Memory,addr:int)
    requires book::may_grant(b,id,to,c,rs,ctx,p), faithful(alias::events(b.tape),mem),
        interval::first(b.epochs[id].sp)<=addr<interval::end(b.epochs[id].sp)
    ensures ({
        let i=addr/4096-interval::floor(b.epochs[id].sp);
        let post=book::grant(b,id,to,rs);
        mem(b.tape.len() as int,rs[i].frame,addr%4096)==0 &&
        post.cells[rs[i].frame] == (book::Cell{owner:to,generation:Some(rs[i].allocation as nat)})
    })
{
    grant_snapshot(b,id,to,c,rs,ctx,p,mem);
    let sp=b.epochs[id].sp; let pages=completed(sp,to,rs);
    interval::exact_full(sp,pages,to);
    interval::zero_at(sp,pages,to,addr,view(mem,b.tape.len() as int));
    let i=addr/4096-interval::floor(sp); assert(pages[i].origin.pfn==rs[i].frame);
}

pub fn retain_page(xs:&[Event],start:usize,stop:usize,p:Page) -> (out:Option<Page>)
    ensures out.is_some() == (start<=stop<=xs.len()),
        out.is_some() ==> out.unwrap()==renewed(p,stable(xs@,start as int,stop as int,p.origin.pfn))
{
    if start>stop || stop>xs.len() { return None; }
    let mut i=start;
    let mut keep=true;
    while i<stop
        invariant start<=i<=stop<=xs.len(), keep==stable(xs@,start as int,i as int,p.origin.pfn)
        decreases stop-i
    {
        let e=xs[i];
        if e.kind==Kind::Unknown || (e.frame==p.origin.pfn &&
            (e.kind==Kind::Write || e.kind==Kind::OutsideAccess ||
             e.kind==Kind::Allocate || e.kind==Kind::FinalReference)) { keep=false; }
        proof {
            if stable(xs@,start as int,i as int,p.origin.pfn) && quiet(e,p.origin.pfn) {
                assert forall|j:int| start<=j<i+1 implies quiet(#[trigger] xs@[j],p.origin.pfn) by {
                    if j<i { assert(quiet(xs@[j],p.origin.pfn)); }
                }
            }
        }
        i+=1;
    }
    Some(Page{origin:p.origin,report:Progress{exclusive:p.report.exclusive && keep,..p.report}})
}
pub proof fn still_credited(xs:Seq<Event>,sp:u64,pages:Seq<Page>,owner:u64,a:int,
                            start:int,stop:int)
    requires 0<=start<=stop<=xs.len(), interval::first(sp)<=a<interval::end(sp),
        0<=a/4096-interval::floor(sp)<pages.len()
    ensures interval::credits(sp,refresh(xs,pages,start,stop),owner,a) ==
        (interval::credits(sp,pages,owner,a) &&
         stable(xs,start,stop,pages[a/4096-interval::floor(sp)].origin.pfn))
{
    let i=a/4096-interval::floor(sp);
    assert(refresh(xs,pages,start,stop)[i] ==
        renewed(pages[i],stable(xs,start,stop,pages[i].origin.pfn)));
}

// Polling twice cannot restore an earlier incarnation, even if a later
// allocation reuses both the PFN and its numeric lease.
pub proof fn split(xs:Seq<Event>,pages:Seq<Page>,start:int,mid:int,stop:int)
    requires 0<=start<=mid<=stop<=xs.len()
    ensures refresh(xs,refresh(xs,pages,start,mid),mid,stop) == refresh(xs,pages,start,stop)
{
    let part=refresh(xs,pages,start,mid);
    let both=refresh(xs,part,mid,stop);
    let once=refresh(xs,pages,start,stop);
    assert(both =~= once) by {
        assert forall|j:int| 0<=j<pages.len() implies #[trigger] both[j]==once[j] by {
            let f=pages[j].origin.pfn;
            assert(part[j]==renewed(pages[j],stable(xs,start,mid,f)));
            if stable(xs,start,mid,f) && stable(xs,mid,stop,f) {
                assert forall|i:int| start<=i<stop implies quiet(#[trigger] xs[i],f) by {
                    if i<mid { assert(quiet(xs[i],f)); } else { assert(quiet(xs[i],f)); }
                }
            }
            assert(both[j]==renewed(part[j],stable(xs,mid,stop,f)));
            assert(once[j]==renewed(pages[j],stable(xs,start,stop,f)));
        }
    }
}

pub fn remaining(xs:&[Event], start:usize, stop:usize, sp:u64, pages:&[Page], owner:u64)
    -> (out:Option<u64>)
    ensures out.is_some() == (start<=stop<=xs.len() && interval::valid_sp(sp) &&
            pages.len()==interval::ceiling(sp)-interval::floor(sp)+1),
        out.is_some() ==> out.unwrap()==interval::weight(sp,refresh(xs@,pages@,start as int,stop as int),
                                                         owner,pages@.len()),
        out.is_some() ==> out.unwrap()<=8168,
        out.is_some() ==> ((out.unwrap()==8168)==
                            interval::full(sp,refresh(xs@,pages@,start as int,stop as int),owner))
{
    if start>stop || stop>xs.len() || pages.len()>3 { return None; }
    let mut rebuilt=Vec::new();
    let mut i=0usize;
    let ghost after=refresh(xs@,pages@,start as int,stop as int);
    while i<pages.len()
        invariant i<=pages.len()<=3, start<=stop<=xs.len(), after.len()==pages.len(),
            after==refresh(xs@,pages@,start as int,stop as int),
            rebuilt@ == after.take(i as int)
        decreases pages.len()-i
    {
        let made=retain_page(xs,start,stop,pages[i]).unwrap();
        assert(made==after[i as int]);
        rebuilt.push(made);
        assert(rebuilt@ =~= after.take(i+1));
        i+=1;
    }
    assert(rebuilt@ =~= after);
    interval::coverage(sp,&rebuilt,owner)
}

pub open spec fn idle(b:book::Book,f:u64,to:u64,g:nat) -> bool {
    b.cells.contains_key(f) && b.cells[f]==(book::Cell{owner:to,generation:Some(g)})
    && forall|id:u64,j:int| book::active(b,id) && 0<=j<b.epochs[id].claims.len() ==>
        (#[trigger] b.epochs[id].claims[j]).frame!=f
}

pub proof fn idle_after_grant(b:book::Book,id:u64,to:u64,c:usize,rs:Seq<Row>,
                              ctx:Seq<alias::Context>,p:alias::Platform,j:int)
    requires book::may_grant(b,id,to,c,rs,ctx,p), 0<=j<rs.len()
    ensures idle(book::grant(b,id,to,rs),rs[j].frame,to,rs[j].allocation as nat)
{
    let post=book::grant(b,id,to,rs); let f=rs[j].frame;
    book::granted_cell(b,id,to,c,rs,ctx,p,j);
    assert(book::contains_frame(rs,f));
    assert forall|k:u64,h:int| book::active(post,k) && 0<=h<post.epochs[k].claims.len()
        implies (#[trigger] post.epochs[k].claims[h]).frame!=f by {
        assert(k!=id && post.epochs[k]==b.epochs[k]);
        assert(!book::contains_frame(rs,b.epochs[k].claims[h].frame));
    }
}

// An accepted claim on the watched PFN ends the idle horizon even if the new
// worker has the same principal. Rejected and disjoint operations can proceed.
pub open spec fn unaffected(b:book::Book,a:book::Action,f:u64) -> bool {
    match a {
        book::Action::Observe(s) => quiet(s.e,f),
        book::Action::Enroll(id,o,sp,fs) => !book::may_enroll(b,id,o,sp,fs) || !fs.contains(f),
        book::Action::Transfer(id,to,c,rs,cx,p) => !book::may_grant(b,id,to,c,rs,cx,p)
                                                   || !book::contains_frame(rs,f),
    }
}
pub open spec fn guarded(b:book::Book,actions:Seq<book::Action>,f:u64) -> bool
    decreases actions.len()
{
    actions.len()==0 || (guarded(b,actions.drop_last(),f) &&
        unaffected(book::run(b,actions.drop_last()),actions.last(),f))
}

pub proof fn one_action(b:book::Book,a:book::Action,f:u64,to:u64,g:nat)
    requires idle(b,f,to,g), unaffected(b,a,f)
    ensures idle(book::step(b,a),f,to,g)
{
    let post=book::step(b,a);
    match a {
        book::Action::Observe(_) => {},
        book::Action::Enroll(id,o,sp,fs) => if book::may_enroll(b,id,o,sp,fs) {
            assert forall|k:u64,h:int| book::active(post,k) && 0<=h<post.epochs[k].claims.len()
                implies (#[trigger] post.epochs[k].claims[h]).frame!=f by {
                if k==id { assert(post.epochs[k].claims[h].frame==fs[h]); }
                else { assert(post.epochs[k]==b.epochs[k]); assert(b.epochs[k].claims[h].frame!=f); }
            }
        },
        book::Action::Transfer(id,o,c,rs,cx,p) => if book::may_grant(b,id,o,c,rs,cx,p) {
            assert(post.cells[f]==b.cells[f]);
            assert forall|k:u64,h:int| book::active(post,k) && 0<=h<post.epochs[k].claims.len()
                implies (#[trigger] post.epochs[k].claims[h]).frame!=f by {
                assert(k!=id && post.epochs[k]==b.epochs[k]); assert(b.epochs[k].claims[h].frame!=f);
            }
        },
    }
}

pub proof fn idle_trace(b:book::Book,actions:Seq<book::Action>,f:u64,to:u64,g:nat)
    requires idle(b,f,to,g), guarded(b,actions,f)
    ensures ({
        let after=book::run(b,actions);
        idle(after,f,to,g) && b.tape.len()<=after.tape.len() &&
        after.tape.take(b.tape.len() as int)==b.tape &&
        stable(alias::events(after.tape),b.tape.len() as int,after.tape.len() as int,f)
    })
    decreases actions.len()
{
    if actions.len()==0 { assert(b.tape.take(b.tape.len() as int) =~= b.tape); }
    else {
        let pre=book::run(b,actions.drop_last());
        let a=actions.last();
        let after=book::step(pre,a);
        idle_trace(b,actions.drop_last(),f,to,g);
        one_action(pre,a,f,to,g);
        match a {
            book::Action::Observe(s) => {
                assert(after.tape.take(b.tape.len() as int) =~= b.tape);
                let es=alias::events(after.tape);
                assert forall|i:int| b.tape.len()<=i<after.tape.len() implies quiet(#[trigger] es[i],f) by {
                    if i==pre.tape.len() { assert(es[i]==s.e); }
                    else {
                        assert(es[i]==alias::events(pre.tape)[i]);
                        assert(quiet(alias::events(pre.tape)[i],f));
                    }
                }
            },
            _=> { assert(after.tape==pre.tape); }
        }
    }
}

pub proof fn prefix_law(xs:Seq<Event>,ys:Seq<Event>,mem:Memory)
    requires xs.len()<=ys.len(), xs==ys.take(xs.len() as int), faithful(ys,mem)
    ensures faithful(xs,mem)
{
    assert forall|i:int,f:u64,o:int| 0<=i<xs.len() && 0<=o<4096 implies
        #[trigger] effect(xs[i],mem(i,f,o),mem(i+1,f,o),f) by {
        assert(ys[i]==xs[i]);
        assert(effect(ys[i],mem(i,f,o),mem(i+1,f,o),f));
    }
}

// This theorem needs one local physical-event interpretation on the complete
// reached tape. It does not start the later period with an assumed zero byte.
pub proof fn from_clear_through_idle(b:book::Book,id:u64,to:u64,c:usize,rs:Seq<Row>,
    cx:Seq<alias::Context>,p:alias::Platform,mem:Memory,actions:Seq<book::Action>,addr:int)
    requires book::may_grant(b,id,to,c,rs,cx,p),
        interval::first(b.epochs[id].sp)<=addr<interval::end(b.epochs[id].sp),
        ({
            let post=book::grant(b,id,to,rs); let f=rs[addr/4096-interval::floor(b.epochs[id].sp)].frame;
            guarded(post,actions,f) && faithful(alias::events(book::run(post,actions).tape),mem)
        })
    ensures ({
        let row=rs[addr/4096-interval::floor(b.epochs[id].sp)];
        let after=book::run(book::grant(b,id,to,rs),actions);
        idle(after,row.frame,to,row.allocation as nat) &&
            mem(after.tape.len() as int,row.frame,addr%4096)==0
    })
{
    let post=book::grant(b,id,to,rs);
    let after=book::run(post,actions);
    let j=addr/4096-interval::floor(b.epochs[id].sp); let r=rs[j];
    ledger::covered_byte(alias::events(b.tape),b.epochs[id].sp,b.epochs[id].owner,to,c,id,rs,addr);
    idle_after_grant(b,id,to,c,rs,cx,p,j);
    idle_trace(post,actions,r.frame,to,r.allocation as nat);
    let xs=alias::events(post.tape); let ys=alias::events(after.tape);
    assert(xs =~= ys.take(xs.len() as int)) by {
        assert forall|i:int| 0<=i<xs.len() implies xs[i]==#[trigger] ys.take(xs.len() as int)[i] by {
            assert(post.tape[i]==after.tape.take(post.tape.len() as int)[i]);
        }
    }
    prefix_law(xs,ys,mem);
    grant_interval_zero(b,id,to,c,rs,cx,p,mem,addr);
    carry(ys,mem,r.frame,addr%4096,xs.len() as int,ys.len() as int);
}

}
