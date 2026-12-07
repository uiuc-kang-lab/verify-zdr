use vstd::prelude::*;
use crate::{alias, ledger};
use ledger::{Event, Kind, Row};

verus! {

// None denotes the original inventory. A later generation is the zero-based allocation
// position on the book's one physical event tape, independent of reusable u64 lease names.
pub struct Cell { pub owner: u64, pub generation: Option<nat> }
pub struct Claim { pub frame: u64, pub generation: Option<nat> }
pub struct Epoch {
    pub owner: u64, pub sp: u64, pub opened: nat, pub claims: Seq<Claim>, pub retired: bool,
}
pub struct Book { pub tape: Seq<alias::Slot>, pub cells: Map<u64,Cell>, pub epochs: Map<u64,Epoch> }

pub open spec fn initial(owners: Map<u64,u64>) -> Book {
    Book { tape: Seq::empty(), cells: owners.map_values(|o:u64| Cell{owner:o,generation:None}),
           epochs: Map::empty() }
}
pub open spec fn active(b: Book, id: u64) -> bool {
    b.epochs.contains_key(id) && !b.epochs[id].retired
}
pub open spec fn index(n:nat, i:int) -> bool { 0 <= i < n }
pub open spec fn recorded(tape: Seq<alias::Slot>, f:u64, cell:Cell) -> bool {
    match cell.generation {
        None => true,
        Some(g) => g < tape.len() && tape[g as int].e.kind == Kind::Allocate &&
            tape[g as int].e.frame == f && tape[g as int].e.recipient == cell.owner,
    }
}
pub open spec fn newer(i:int, generation:Option<nat>) -> bool {
    match generation {None => true, Some(old) => old < i}
}
pub open spec fn no_prior_replacement(tape:Seq<alias::Slot>,f:u64,g:Option<nat>,end:nat) -> bool {
    forall|i:int| 0<=i<end && newer(i,g) ==> {
        let e=(#[trigger] tape[i]).e;
        e.kind!=Kind::Unknown && (e.frame!=f || (e.kind!=Kind::Allocate && e.kind!=Kind::FinalReference && e.kind!=Kind::OutsideAccess))
    }
}
pub open spec fn backed(b:Book, id:u64, i:int) -> bool {
    let ep = b.epochs[id];
    let h = ep.claims[i];
    b.cells.contains_key(h.frame) && b.cells[h.frame] == (Cell{owner: ep.owner,generation:h.generation})
    && newer(ep.opened as int, h.generation) && ep.opened <= b.tape.len()
    && no_prior_replacement(b.tape,h.frame,h.generation,ep.opened)
}
pub open spec fn sound(b:Book) -> bool {
    (forall|f:u64| #[trigger] b.cells.contains_key(f) ==> recorded(b.tape,f,b.cells[f]))
    && (forall|id:u64, i:int| active(b,id) && index(b.epochs[id].claims.len(),i)
        ==> #[trigger] backed(b,id,i))
}

pub open spec fn current(b:Book, f:u64, owner:u64) -> bool {
    b.cells.contains_key(f) && b.cells[f].owner == owner && recorded(b.tape,f,b.cells[f])
    && newer(b.tape.len() as int,b.cells[f].generation)
    && no_prior_replacement(b.tape,f,b.cells[f].generation,b.tape.len())
}
pub open spec fn may_enroll(b:Book, id:u64, owner:u64, sp:u64, frames:Seq<u64>) -> bool {
    !b.epochs.contains_key(id) && 11016 <= sp < 549755813888 && sp % 16 == 0
    && frames.len() == ledger::hi(sp) - ledger::lo(sp) + 1
    && forall|j:int| index(frames.len(),j) ==> current(b, #[trigger] frames[j], owner)
}
pub open spec fn enroll(b:Book,id:u64,owner:u64,sp:u64,frames:Seq<u64>) -> Book {
    let claims = frames.map_values(|f:u64| Claim{frame:f,generation:b.cells[f].generation});
    let ep = Epoch{owner,sp,opened:b.tape.len(),claims,retired:false};
    Book{epochs:b.epochs.insert(id,ep),..b}
}
pub open spec fn contains_frame(rows:Seq<Row>, f:u64) -> bool {
    exists|j:int| index(rows.len(),j) && (#[trigger] rows[j]).frame == f
}
pub open spec fn selected(rows:Seq<Row>,f:u64) -> Row {
    rows[choose|j:int| index(rows.len(),j) && (#[trigger] rows[j]).frame == f]
}
pub open spec fn foreign_clear(b:Book, id:u64, rs:Seq<Row>) -> bool {
    forall|k:u64, j:int| k != id && active(b,k) && index(b.epochs[k].claims.len(),j)
        ==> !contains_frame(rs,(#[trigger] b.epochs[k].claims[j]).frame)
}
pub open spec fn original_generation(tape:Seq<alias::Slot>,opened:nat,r:Row) -> bool {
    forall|i:int| opened <= i < r.source && i < tape.len() && (#[trigger] tape[i]).e.frame == r.frame
        ==> tape[i].e.kind != Kind::Allocate && tape[i].e.kind != Kind::FinalReference
}
pub open spec fn matches_enrollment(b:Book, id:u64, c:usize, rs:Seq<Row>) -> bool {
    let ep=b.epochs[id];
    active(b,id) && ep.opened <= c && rs.len()==ep.claims.len()
    && forall|j:int| index(rs.len(),j) ==> (#[trigger] rs[j]).frame == ep.claims[j].frame && backed(b,id,j)
        && original_generation(b.tape,ep.opened,rs[j])
}
pub open spec fn may_grant(b:Book,id:u64,to:u64,c:usize,rs:Seq<Row>,cx:Seq<alias::Context>,p:alias::Platform) -> bool {
    matches_enrollment(b,id,c,rs) && foreign_clear(b,id,rs)
    && alias::authority(b.tape,b.epochs[id].sp,b.epochs[id].owner,to,c,id,rs,cx,p)
}
pub open spec fn grant(b:Book,id:u64,to:u64,rs:Seq<Row>) -> Book {
    let cells = b.cells.map_entries(|f:u64,old:Cell|
        if contains_frame(rs,f) { Cell {owner:to,generation:Some(selected(rs,f).allocation as nat)} } else {old});
    Book{cells,epochs:b.epochs.insert(id,Epoch{retired:true,..b.epochs[id]}),..b}
}

pub enum Action {
    Observe(alias::Slot), Enroll(u64,u64,u64,Seq<u64>),
    Transfer(u64,u64,usize,Seq<Row>,Seq<alias::Context>,alias::Platform),
}
pub open spec fn step(b:Book,x:Action) -> Book {
    match x {
        Action::Observe(s) => Book{tape:b.tape.push(s),..b},
        Action::Enroll(id,o,sp,fs) => if may_enroll(b,id,o,sp,fs) {enroll(b,id,o,sp,fs)} else {b},
        Action::Transfer(id,to,c,rs,cx,p) => if may_grant(b,id,to,c,rs,cx,p) {grant(b,id,to,rs)} else {b},
    }
}
pub open spec fn run(b:Book, xs:Seq<Action>) -> Book decreases xs.len() {
    if xs.len()==0 {b} else {step(run(b,xs.drop_last()),xs.last())}
}

// Two distinct allocation indices for one physical frame cannot both survive to
// one grant. All input rows use the unmodified single-epoch evidence relation.
pub proof fn same_generation(xs:Seq<Event>, sp:u64, owner:u64, to:u64, c:usize,
                            id:u64, rs:Seq<Row>, i:int,j:int)
    requires ledger::candidate(xs,sp,owner,to,c,id,rs), index(rs.len(),i),index(rs.len(),j),
        rs[i].frame==rs[j].frame
    ensures rs[i].allocation == rs[j].allocation
{
    let a=rs[i]; let b=rs[j];
    assert(ledger::row_ok(xs,sp,ledger::lo(sp)+i,id,to,c,a));
    assert(ledger::row_ok(xs,sp,ledger::lo(sp)+j,id,to,c,b));
    if a.allocation < b.allocation {
        assert(ledger::allowed(xs[b.allocation as int],b.allocation as int,a,
            xs[a.source as int].batch,ledger::lo(sp)+i,id));
    } else if b.allocation < a.allocation {
        assert(ledger::allowed(xs[a.allocation as int],a.allocation as int,b,
            xs[b.source as int].batch,ledger::lo(sp)+j,id));
    }
}

pub proof fn granted_cell(b:Book,id:u64,to:u64,c:usize,rs:Seq<Row>,cx:Seq<alias::Context>,p:alias::Platform,j:int)
    requires may_grant(b,id,to,c,rs,cx,p),index(rs.len(),j)
    ensures ({
        let post=grant(b,id,to,rs);
        let r=rs[j]; let ep=b.epochs[id]; let g=r.allocation as nat;
        post.cells.contains_key(r.frame) && post.cells[r.frame] == (Cell{owner:to,generation:Some(g)})
        && newer(g as int,ep.claims[j].generation) && ep.opened <= c < r.allocation
        && recorded(post.tape,r.frame,post.cells[r.frame])
    })
{
    let f=rs[j].frame;
    let ep=b.epochs[id];
    assert(backed(b,id,j));
    assert(ep.claims[j].frame==f);
    assert(contains_frame(rs,f));
    let h=choose|h:int| index(rs.len(),h) && (#[trigger] rs[h]).frame==f;
    assert(selected(rs,f)==rs[h]);
    let xs=alias::events(b.tape);
    assert(ledger::row_ok(xs,ep.sp,ledger::lo(ep.sp)+j,id,to,c,rs[j]));
    same_generation(xs,ep.sp,ep.owner,to,c,id,rs,j,h);
    assert(xs[rs[j].allocation as int]==b.tape[rs[j].allocation as int].e);
}

pub proof fn step_sound(b:Book,x:Action)
    requires sound(b)
    ensures sound(step(b,x))
{
    match x {
        Action::Observe(s) => {
            let post=step(b,x);
            assert forall|f:u64| #[trigger] post.cells.contains_key(f) implies recorded(post.tape,f,post.cells[f]) by {
                assert(recorded(b.tape,f,b.cells[f]));
                if let Some(g)=b.cells[f].generation {
                    assert(post.tape[g as int]==b.tape[g as int]);
                }
            }
            assert forall|id:u64,j:int| active(post,id) && index(post.epochs[id].claims.len(),j)
                implies #[trigger] backed(post,id,j) by {
                assert(backed(b,id,j));
                let ep=b.epochs[id]; let claim=ep.claims[j];
                assert forall|i:int| 0<=i<ep.opened && newer(i,claim.generation) implies {
                    let e=(#[trigger] post.tape[i]).e;
                    e.kind!=Kind::Unknown && (e.frame!=claim.frame || (e.kind!=Kind::Allocate && e.kind!=Kind::FinalReference && e.kind!=Kind::OutsideAccess))
                } by {assert(b.tape[i]==post.tape[i]);}
            }
        },
        Action::Enroll(id,o,sp,fs) => if may_enroll(b,id,o,sp,fs) {
            let post=step(b,x);
            assert forall|k:u64,j:int| active(post,k) && index(post.epochs[k].claims.len(),j)
                implies #[trigger] backed(post,k,j) by {
                if k==id {
                    assert(current(b,fs[j],o));
                    assert(post.epochs[k].claims[j].frame==fs[j]);
                } else {assert(backed(b,k,j));}
            }
        },
        Action::Transfer(id,to,c,rs,cx,p) => if may_grant(b,id,to,c,rs,cx,p) {
            let post=step(b,x);
            assert forall|f:u64| #[trigger] post.cells.contains_key(f) implies recorded(post.tape,f,post.cells[f]) by {
                if contains_frame(rs,f) {
                    let j=choose|j:int| index(rs.len(),j) && (#[trigger] rs[j]).frame==f;
                    granted_cell(b,id,to,c,rs,cx,p,j);
                } else {assert(recorded(b.tape,f,b.cells[f]));}
            }
            assert forall|k:u64,j:int| active(post,k) && index(post.epochs[k].claims.len(),j)
                implies #[trigger] backed(post,k,j) by {
                assert(k!=id);
                let f=b.epochs[k].claims[j].frame;
                assert(!contains_frame(rs,f));
                assert(backed(b,k,j));
                assert(post.cells[f]==b.cells[f]);
            }
        },
    }
}
pub proof fn every_prefix(owners:Map<u64,u64>,xs:Seq<Action>,n:int)
    requires 0 <= n <= xs.len()
    ensures sound(run(initial(owners),xs.take(n)))
{
    induction(initial(owners),xs.take(n));
}
proof fn induction(b:Book,xs:Seq<Action>)
    requires sound(b)
    ensures sound(run(b,xs))
    decreases xs.len()
{
    if xs.len()>0 {
        induction(b,xs.drop_last());
        step_sound(run(b,xs.drop_last()),xs.last());
    }
}

pub proof fn cannot_replay(b:Book,xs:Seq<Action>,id:u64)
    requires b.epochs.contains_key(id),b.epochs[id].retired
    ensures run(b,xs).epochs.contains_key(id),run(b,xs).epochs[id]==b.epochs[id],
        !active(run(b,xs),id)
    decreases xs.len()
{
    if xs.len()>0 {
        cannot_replay(b,xs.drop_last(),id);
        let pre=run(b,xs.drop_last());
        match xs.last() {
            Action::Observe(_) => {},
            Action::Enroll(k,_,_,_) => { if k==id {assert(pre.epochs.contains_key(k));} },
            Action::Transfer(k,_,_,_,_,_) => { if k==id {assert(!active(pre,k));} },
        }
    }
}

// At a common stopped prefix each affected PFN has a single current recipient
// and allocation generation. A covering byte still carries the original native and
// architecture proof with the owner and start supplied by the enrolled epoch.
pub proof fn transfer_byte(b:Book,id:u64,to:u64,c:usize,rs:Seq<Row>,cx:Seq<alias::Context>,p:alias::Platform,byte:int,n:int)
    requires sound(b), may_grant(b,id,to,c,rs,cx,p),
        b.epochs[id].sp as int-11016<=byte<b.epochs[id].sp as int-2848,
        0<=n<=alias::later(b.tape,rs[byte/4096-ledger::lo(b.epochs[id].sp)]).len()
    ensures ({
        let ep=b.epochs[id]; let j=byte/4096-ledger::lo(ep.sp); let row=rs[j]; let ctx=cx[j];
        let post=grant(b,id,to,rs);
        post.cells[row.frame]==(Cell{owner:to,generation:Some(row.allocation as nat)})
        && newer(row.allocation as int,ep.claims[j].generation) && post.epochs[id].retired
        && original_generation(b.tape,ep.opened,row)
        && b.tape[c as int].e.epoch==id && b.tape[row.removed as int].e.page==byte/4096
        && b.tape[row.clear as int].e.frame==row.frame && b.tape[row.clear as int].e.bytes==4096
        && b.tape[row.clear as int].e.lease==b.tape[row.allocation as int].e.lease
        && (forall|i:int,v:nat| crate::translations::eligible(ctx.m,i) && v<134217728 ==>
           !#[trigger] crate::translations::can_translate(crate::translations::run(ctx.m,alias::later(b.tape,row).take(n)),i,v,row.frame as nat))
        && (forall|k:u64,j:int| k!=id && active(b,k) && index(b.epochs[k].claims.len(),j)
            ==> (#[trigger] b.epochs[k].claims[j]).frame!=row.frame && backed(b,k,j)==backed(post,k,j))
    })
{
    let ep=b.epochs[id];
    let j=byte/4096-ledger::lo(ep.sp);
    ledger::covered_byte(alias::events(b.tape),ep.sp,ep.owner,to,c,id,rs,byte);
    granted_cell(b,id,to,c,rs,cx,p,j);
    assert(b.tape.take(b.tape.len() as int) =~= b.tape);
    alias::release_at_cut(b.tape,b.tape.len() as int,ep.sp,ep.owner,to,c,id,rs,cx,p,byte,n);
    assert(contains_frame(rs,rs[j].frame));
    let post=grant(b,id,to,rs);
    assert forall|k:u64,h:int| k!=id && active(b,k) && index(b.epochs[k].claims.len(),h)
        implies (#[trigger] b.epochs[k].claims[h]).frame!=rs[j].frame && backed(b,k,h)==backed(post,k,h) by {
        let f=b.epochs[k].claims[h].frame;
        assert(!contains_frame(rs,f));
        assert(backed(b,k,h));
        assert(post.cells[f]==b.cells[f]);
    }
}

pub open spec fn advances(a:Cell,b:Cell) -> bool {
    a == b || (b.generation.is_some() && newer(b.generation.unwrap() as int,a.generation))
}
pub proof fn monotone(b:Book,xs:Seq<Action>,f:u64)
    requires sound(b),b.cells.contains_key(f)
    ensures run(b,xs).cells.contains_key(f),advances(b.cells[f],run(b,xs).cells[f])
    decreases xs.len()
{
    if xs.len()>0 {
        let pre=run(b,xs.drop_last()); let x=xs.last();
        induction(b,xs.drop_last()); monotone(b,xs.drop_last(),f);
        match x {
            Action::Observe(_) | Action::Enroll(_,_,_,_) => {},
            Action::Transfer(id,to,c,rs,cx,p) => {
                if may_grant(pre,id,to,c,rs,cx,p) && contains_frame(rs,f) {
                    let j=choose|j:int| index(rs.len(),j) && (#[trigger] rs[j]).frame==f;
                    granted_cell(pre,id,to,c,rs,cx,p,j);
                    assert(backed(pre,id,j));
                    assert(pre.epochs[id].claims[j].frame==f);
                }
            },
        }
        assert(advances(pre.cells[f],step(pre,x).cells[f]));
    }
}

// At the matched allocation the latest custody generation has a single physical
// final-release witness since the original acquired generation. A new numeric
// lease therefore cannot hide an intermediate free or reuse.
pub proof fn exact_incarnation(b:Book,id:u64,to:u64,c:usize,rs:Seq<Row>,cx:Seq<alias::Context>,p:alias::Platform,j:int,i:int)
    requires may_grant(b,id,to,c,rs,cx,p),index(rs.len(),j),
        0<=i<rs[j].allocation,newer(i,b.epochs[id].claims[j].generation),
        b.tape[i].e.frame==rs[j].frame
    ensures b.tape[i].e.kind!=Kind::Allocate,
        b.tape[i].e.kind==Kind::FinalReference ==> i==rs[j].last
{
    let r=rs[j]; let ep=b.epochs[id]; let xs=alias::events(b.tape);
    assert(backed(b,id,j));
    assert(original_generation(b.tape,ep.opened,r));
    assert(ledger::row_ok(xs,ep.sp,ledger::lo(ep.sp)+j,id,to,c,r));
    assert(xs[i]==b.tape[i].e);
    if i<ep.opened {
        assert(no_prior_replacement(b.tape,r.frame,ep.claims[j].generation,ep.opened));
    } else if i>r.source {
        assert(ledger::allowed(xs[i],i,r,xs[r.source as int].batch,ledger::lo(ep.sp)+j,id));
    }
}

// An active foreign worker can block a transfer even when its own cancellation
// has not started. Failed requests leave both owners and all token identities intact.
pub proof fn foreign_pin_blocks(b:Book,id:u64,to:u64,c:usize,rs:Seq<Row>,cx:Seq<alias::Context>,p:alias::Platform,
                                peer:u64,h:int,j:int)
    requires peer!=id,active(b,peer),index(b.epochs[peer].claims.len(),h),index(rs.len(),j),
        b.epochs[peer].claims[h].frame==rs[j].frame
    ensures !may_grant(b,id,to,c,rs,cx,p),step(b,Action::Transfer(id,to,c,rs,cx,p))==b
{
    assert(contains_frame(rs,rs[j].frame));
    if foreign_clear(b,id,rs) {
        assert(!contains_frame(rs,b.epochs[peer].claims[h].frame));
    }
}

// A later admission for any just-transferred frame must name its new principal
// and records the allocation position reached by that previous completed grant.
pub proof fn next_owner(b:Book,id:u64,to:u64,c:usize,rs:Seq<Row>,cx:Seq<alias::Context>,p:alias::Platform,
                        j:int,next:u64,owner:u64,sp:u64,frames:Seq<u64>,h:int)
    requires may_grant(b,id,to,c,rs,cx,p),index(rs.len(),j),index(frames.len(),h),frames[h]==rs[j].frame,
        may_enroll(grant(b,id,to,rs),next,owner,sp,frames)
    ensures owner==to,next!=id,
        enroll(grant(b,id,to,rs),next,owner,sp,frames).epochs[next].claims[h].generation==Some(rs[j].allocation as nat)
{
    granted_cell(b,id,to,c,rs,cx,p,j);
    assert(current(grant(b,id,to,rs),frames[h],owner));
}
}
