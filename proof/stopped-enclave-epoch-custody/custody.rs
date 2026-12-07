use vstd::prelude::*;

verus! {

// A single boot, from the successful service fork. Parent-specific IDs refer
// to original child relationships. Equality on a recycled PID is insufficient.
#[derive(PartialEq, Eq)]
enum Inner { Waiting, Reaped, StopSent, ParkReaped, ParkUnconfirmed }
#[derive(PartialEq, Eq)]
enum Outer { Waiting, OriginalReaped, Returned }
struct Control { inner: Inner, outer: Outer, stopped: bool, frozen: bool }
#[derive(PartialEq, Eq)]
struct Key { domain: int, backing: int, generation: nat }
#[derive(PartialEq, Eq)]
enum Port { Cpu(nat), Device(nat) }
// Distinct submissions must have distinct generation-qualified IDs until
// retirement, and completions must identify the same source and destination.
#[derive(PartialEq, Eq)]
struct Ticket { id: nat, generation: nat, src: Key, dst: Key }
struct Row {
    held: bool,
    dirty: bool,
    live: Set<Port>,
    revoking: Set<Port>,
    pending: Set<Ticket>,
}
enum Event {
    Pause, Stop, WaitInterrupted, WorkerReaped, FailedWaitAndKill, ReturningPoweroff,
    OtherChildReaped, ServiceReaped, ReturningRestart, ProducersFrozen,
    Write(Key), Grant(Key, Port), RequestRevoke(Key, Port), RevokeAcknowledged(Key, Port),
    Submit(Ticket), Complete(Ticket), Sanitized(Key), PlatformRelease(Key),
}
spec fn start() -> Control {
    Control { inner: Inner::Waiting, outer: Outer::Waiting, stopped: false, frozen: false }
}
spec fn reaped(c: Control) -> bool {
    c.inner == Inner::Reaped || c.inner == Inner::ParkReaped
}
spec fn ctrl_ok(c: Control, e: Event) -> bool {
    match e {
        Event::WorkerReaped | Event::FailedWaitAndKill | Event::WaitInterrupted =>
            c.outer == Outer::Waiting && c.inner == Inner::Waiting,
        Event::ReturningPoweroff => c.outer == Outer::Waiting
            && (c.inner == Inner::Reaped || c.inner == Inner::StopSent),
        Event::OtherChildReaped | Event::ServiceReaped => c.outer == Outer::Waiting,
        Event::ReturningRestart => c.outer == Outer::OriginalReaped,
        Event::ProducersFrozen => c.stopped && reaped(c),
        _ => true,
    }
}
spec fn control(c: Control, e: Event) -> Control {
    match e {
        Event::Stop => Control { stopped: true, ..c },
        Event::WorkerReaped => Control { inner: Inner::Reaped, ..c },
        Event::FailedWaitAndKill => Control { inner: Inner::StopSent, ..c },
        Event::ReturningPoweroff => Control {
            inner: if reaped(c) { Inner::ParkReaped } else { Inner::ParkUnconfirmed }, ..c },
        Event::ServiceReaped => Control { outer: Outer::OriginalReaped, ..c },
        Event::ReturningRestart => Control { outer: Outer::Returned, ..c },
        Event::ProducersFrozen => Control { frozen: true, ..c },
        _ => c,
    }
}
spec fn mentions(k: Key, t: Ticket) -> bool { t.src == k || t.dst == k }
spec fn drained(r: Row) -> bool {
    r.live.is_empty() && r.revoking.is_empty() && r.pending.is_empty()
}
spec fn safe(c: Control, r: Row) -> bool {
    (c.frozen ==> c.stopped && reaped(c))
    && (!r.held ==> c.frozen && !r.dirty && drained(r))
    && r.revoking.subset_of(r.live)
}
// Apply one common event to each identity in the complete inventory. Guards
// must hold for *all* rows, including both endpoints of a submission.
spec fn row_ok(c: Control, r: Row, k: Key, e: Event) -> bool {
    match e {
        Event::Write(a) if a == k => !c.frozen && r.held,
        Event::Grant(a,p) if a == k => !c.frozen && r.held && !r.live.contains(p),
        Event::RequestRevoke(a,p) if a == k => r.live.contains(p),
        Event::RevokeAcknowledged(a,p) if a == k => r.revoking.contains(p),
        Event::Submit(t) if mentions(k,t) =>
            !c.frozen && r.held && !r.pending.contains(t),
        Event::Complete(t) if mentions(k,t) => r.pending.contains(t),
        Event::Sanitized(a) if a == k => c.frozen && r.held && drained(r),
        Event::PlatformRelease(a) if a == k =>
            c.frozen && r.held && drained(r) && !r.dirty,
        _ => true,
    }
}
spec fn row(r: Row, k: Key, e: Event) -> Row {
    match e {
        Event::Write(a) if a == k => Row { dirty: true, ..r },
        Event::Grant(a,p) if a == k => Row { live: r.live.insert(p), ..r },
        Event::RequestRevoke(a,p) if a == k => Row { revoking: r.revoking.insert(p), ..r },
        Event::RevokeAcknowledged(a,p) if a == k =>
            Row { live: r.live.remove(p), revoking: r.revoking.remove(p), ..r },
        Event::Submit(t) if mentions(k,t) => Row { pending: r.pending.insert(t), ..r },
        Event::Complete(t) if mentions(k,t) =>
            Row { pending: r.pending.remove(t), dirty: r.dirty || t.dst == k, ..r },
        Event::Sanitized(a) if a == k => Row { dirty: false, ..r },
        Event::PlatformRelease(a) if a == k => Row { held: false, ..r },
        _ => r,
    }
}

proof fn one_step(c: Control, r: Row, k: Key, e: Event)
    requires safe(c,r), ctrl_ok(c,e), row_ok(c,r,k,e),
    ensures safe(control(c,e),row(r,k,e)),
        c.stopped ==> control(c,e).stopped, c.frozen ==> control(c,e).frozen,
        reaped(c) ==> reaped(control(c,e)),
        !r.held ==> row(r,k,e) == r,
{
    match e {
        Event::Complete(t) => { if r.pending.contains(t) { assert(!r.pending.is_empty()); } },
        Event::RequestRevoke(_,p) | Event::RevokeAcknowledged(_,p) => {
            if r.revoking.contains(p) { assert(r.live.contains(p)); }
            if r.live.contains(p) { assert(!r.live.is_empty()); }
        },
        _ => {},
    }
}
spec fn all_ok(c: Control, rows: Map<Key,Row>, e: Event) -> bool {
    ctrl_ok(c,e) && (forall |k:Key| rows.dom().contains(k) ==>
        #[trigger] row_ok(c,rows[k],k,e))
    && match e {
        Event::Submit(t) => rows.dom().contains(t.src) && rows.dom().contains(t.dst)
            && (forall |k:Key, u:Ticket| rows.dom().contains(k) && #[trigger] rows[k].pending.contains(u)
                ==> u.id != t.id || u.generation != t.generation),
        Event::Complete(t) => rows.dom().contains(t.src) && rows.dom().contains(t.dst),
        Event::Write(k) | Event::Grant(k,_) | Event::RequestRevoke(k,_) |
        Event::RevokeAcknowledged(k,_) | Event::Sanitized(k) | Event::PlatformRelease(k) =>
            rows.dom().contains(k),
        _ => true,
    }
}
spec fn all_rows(rows: Map<Key,Row>, e: Event) -> Map<Key,Row> {
    Map::new(rows.dom(), |k:Key| row(rows[k],k,e))
}
spec fn admitted(cs: Seq<Control>, rs: Seq<Map<Key,Row>>, es: Seq<Event>) -> bool {
    cs.len() == es.len()+1 && rs.len() == cs.len()
    && cs[0] == start()
    && (forall |k:Key,t:Ticket| rs[0].dom().contains(k) && #[trigger] rs[0][k].pending.contains(t)
         ==> mentions(k,t) && rs[0].dom().contains(t.src) && rs[0].dom().contains(t.dst)
             && rs[0][t.src].pending.contains(t) && rs[0][t.dst].pending.contains(t))
    && (forall |k:Key| rs[0].dom().contains(k) ==> (#[trigger] rs[0][k]).held && safe(cs[0],rs[0][k]))
    && (forall |i:int| 0 <= i < es.len() ==>
        #[trigger] all_ok(cs[i],rs[i],es[i]) && cs[i+1] == control(cs[i],es[i])
        && rs[i+1] == all_rows(rs[i],es[i]))
}
// Any finite prefix, also one ending during an interrupted cleanup. The map
// is fixed for this inventory; releasing a generation never removes its row.
proof fn prefixes(cs: Seq<Control>, rs: Seq<Map<Key,Row>>, es: Seq<Event>, k:Key, i:nat)
    requires admitted(cs,rs,es), i <= es.len(), rs[0].dom().contains(k),
    ensures rs[i as int].dom().contains(k), safe(cs[i as int],rs[i as int][k]),
    decreases i,
{
    if i > 0 {
        let j = i as int - 1;
        prefixes(cs,rs,es,k,j as nat);
        assert(all_ok(cs[j],rs[j],es[j]));
        assert(row_ok(cs[j],rs[j][k],k,es[j]));
        one_step(cs[j],rs[j][k],k,es[j]);
    }
}
proof fn paired_ticket(cs: Seq<Control>, rs: Seq<Map<Key,Row>>, es: Seq<Event>, k:Key, t:Ticket, i:nat)
    requires admitted(cs,rs,es), i <= es.len(), rs[i as int].dom().contains(k), rs[i as int][k].pending.contains(t),
    ensures mentions(k,t), rs[i as int].dom().contains(t.src), rs[i as int].dom().contains(t.dst),
        rs[i as int][t.src].pending.contains(t), rs[i as int][t.dst].pending.contains(t),
    decreases i,
{
    if i > 0 {
        let j = i as int - 1;
        assert(all_ok(cs[j],rs[j],es[j]));
        if !(es[j] == Event::Submit(t)) {
            assert(rs[j][k].pending.contains(t));
            paired_ticket(cs,rs,es,k,t,j as nat);
        }
    }
}
proof fn permanently_released(cs: Seq<Control>, rs: Seq<Map<Key,Row>>, es: Seq<Event>, k:Key, lo:nat, hi:nat)
    requires admitted(cs,rs,es), rs[0].dom().contains(k), lo <= hi <= es.len(), !rs[lo as int][k].held,
    ensures rs[hi as int][k] == rs[lo as int][k], !rs[hi as int][k].dirty,
        drained(rs[hi as int][k]), cs[hi as int].stopped && reaped(cs[hi as int]),
    decreases hi-lo,
{
    prefixes(cs,rs,es,k,hi);
    if hi > lo {
        let j = hi as int - 1;
        permanently_released(cs,rs,es,k,lo,j as nat);
        prefixes(cs,rs,es,k,j as nat);
        assert(all_ok(cs[j],rs[j],es[j]));
        assert(row_ok(cs[j],rs[j][k],k,es[j]));
        one_step(cs[j],rs[j][k],k,es[j]);
    }
}
// Inner is waitpid(saved_worker, NULL, 0). PID1 instead uses wait(status)
// and loops on a nonnegative return different from saved_service.
spec fn inner_result(saved:int, result:int, errno:int) -> Event {
    if result == saved { Event::WorkerReaped }
    else if result < 0 && errno == 4 { Event::WaitInterrupted }
    else { Event::FailedWaitAndKill }
}
spec fn outer_nonnegative(saved:int, result:int) -> Event {
    if result == saved { Event::ServiceReaped } else { Event::OtherChildReaped }
}
proof fn two_parent_cuts(child:int, service:int, result:int, errno:int)
    requires child > 0, service > 0,
    ensures reaped(control(start(),inner_result(child,result,errno))) == (result == child),
        result >= 0 ==> !reaped(control(start(),outer_nonnegative(service,result))),
        result >= 0 ==> (control(start(),outer_nonnegative(service,result)).outer
            == Outer::OriginalReaped) == (result == service),
{}
proof fn actual_reap_history(cs: Seq<Control>, rs: Seq<Map<Key,Row>>, es: Seq<Event>, i:nat)
    requires admitted(cs,rs,es), i <= es.len(),
    ensures reaped(cs[i as int]) == (exists |j:int| 0 <= j < i && es[j] is WorkerReaped),
    decreases i,
{
    if i > 0 {
        let j = i as int - 1;
        actual_reap_history(cs,rs,es,j as nat);
        assert(all_ok(cs[j],rs[j],es[j]));
        if es[j] is WorkerReaped { assert(exists |h:int| 0 <= h < i && es[h] is WorkerReaped); }
        if exists |h:int| 0 <= h < i && es[h] is WorkerReaped {
            let h = choose |h:int| 0 <= h < i && es[h] is WorkerReaped;
            if h < j { assert(exists |h:int| 0 <= h < j && es[h] is WorkerReaped); }
        }
    }
}
proof fn protected_pause(c:Control, r:Row, k:Key)
    requires safe(c,r),
    ensures ctrl_ok(c,Event::Pause), row_ok(c,r,k,Event::Pause),
        control(c,Event::Pause) == c, row(r,k,Event::Pause) == r,
        row(r,k,Event::Stop) == r, control(c,Event::Stop).frozen == c.frozen,
{}
proof fn ineffective_stop(k:Key, r:Row)
    ensures !reaped(control(start(),Event::ServiceReaped)),
       !reaped(control(start(),Event::FailedWaitAndKill)),
       !control(start(),Event::Stop).frozen,
       row(r,k,Event::Pause) == r, control(start(),Event::Pause) == start(),
{}
proof fn delayed_transfer_witness(a:Key,b:Key,t:Ticket,p:Port,q:Port)
    requires a != b, a == t.src, b == t.dst, p != q,
{
    let c = start();
    let empty = Row { held:true, dirty:false, live:Set::empty(), revoking:Set::empty(), pending:Set::empty() };
    let a0 = Row {dirty:true, ..empty};
    let gp = Event::Grant(a,p);
    let gq = Event::Grant(a,q);
    assert(row_ok(c,a0,a,gp));
    let a1 = row(a0,a,gp);
    assert(row_ok(c,a1,a,gq));
    let a2 = row(a1,a,gq);
    let submit = Event::Submit(t);
    assert(row_ok(c,a2,a,submit) && row_ok(c,empty,b,submit));
    let a3 = row(a2,a,submit);
    let b1 = row(empty,b,submit);
    let stopped = control(c,Event::Stop);
    let wr = inner_result(31,31,0);
    assert(ctrl_ok(stopped,wr));
    let dead = control(stopped,wr);
    let po = control(dead,Event::ReturningPoweroff);
    assert(ctrl_ok(dead,Event::ReturningPoweroff) && reaped(po));
    let outer = outer_nonnegative(17,17);
    assert(ctrl_ok(po,outer));
    let parent = control(po,outer);
    assert(ctrl_ok(parent,Event::ReturningRestart));
    let ret = control(parent,Event::ReturningRestart);
    assert(ctrl_ok(ret,Event::ProducersFrozen));
    let f = control(ret,Event::ProducersFrozen);
    let rp = Event::RequestRevoke(a,p);
    let aq = Event::RevokeAcknowledged(a,q);
    assert(row_ok(f,a3,a,rp) && !row_ok(f,a3,a,aq));
    let a4 = row(a3,a,rp);
    assert(a4.live.contains(p));
    let ap = Event::RevokeAcknowledged(a,p);
    assert(row_ok(f,a4,a,ap));
    let a5 = row(a4,a,ap);
    assert(a5.live.contains(q) && !a5.live.contains(p));
    let rq = Event::RequestRevoke(a,q);
    assert(row_ok(f,a5,a,rq));
    let a6 = row(a5,a,rq);
    assert(row_ok(f,a6,a,aq));
    let a7 = row(a6,a,aq);
    assert(a7.live =~= Set::<Port>::empty());
    assert(!row_ok(f,a7,a,Event::Sanitized(a)) && !row_ok(f,b1,b,Event::PlatformRelease(b)));
    let done = Event::Complete(t);
    assert(row_ok(f,a7,a,done) && row_ok(f,b1,b,done));
    let a8 = row(a7,a,done);
    let b2 = row(b1,b,done);
    assert(a8.pending =~= Set::<Ticket>::empty());
    assert(a8.revoking =~= Set::<Port>::empty());
    assert(b2.pending =~= Set::<Ticket>::empty());
    assert(b2.dirty && !row_ok(f,b2,b,Event::PlatformRelease(b)));
    assert(row_ok(f,a8,a,Event::Sanitized(a)) && row_ok(f,b2,b,Event::Sanitized(b)));
    let aa = row(a8,a,Event::Sanitized(a));
    let bb = row(b2,b,Event::Sanitized(b));
    assert(row_ok(f,aa,a,Event::PlatformRelease(a)) && row_ok(f,bb,b,Event::PlatformRelease(b)));
    assert(!row(aa,a,Event::PlatformRelease(a)).held && !row(bb,b,Event::PlatformRelease(b)).held);
}
proof fn pending_blocks_disposition(c:Control,r:Row,k:Key,t:Ticket)
    requires r.pending.contains(t),
    ensures !row_ok(c,r,k,Event::PlatformRelease(k)),
        !row_ok(c,r,k,Event::Sanitized(k)),
        t.dst == k ==> row(r,k,Event::Complete(t)).dirty,
{ assert(!r.pending.is_empty()); }
proof fn one_alias_ack_is_local(r:Row,k:Key,p:Port,q:Port)
    requires p != q, r.live.contains(q),
    ensures row(r,k,Event::RevokeAcknowledged(k,p)).live.contains(q),
        row(r,k,Event::RequestRevoke(k,q)).live.contains(q),
{}
}
fn main() {}
