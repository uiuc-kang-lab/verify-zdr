use vstd::prelude::*;
verus! {

// One VMID and one translation regime, with hardware-width ASIDs.
pub struct Entry {
    pub page: nat,
    pub asid: Option<nat>, // None represents a global entry.
    pub frame: nat,
}
pub struct Mapping { pub global: bool, pub frame: nat }
pub struct Cpu { pub user: Option<nat>, pub tlb: Set<Entry>, pub invalidated: bool }
pub struct Machine {
    pub cpus: Seq<Cpu>,
    pub table: Map<(nat, nat), Mapping>,
}
pub struct Retired { pub old_asid: nat, pub frame: nat, pub pages: Set<nat> }

pub enum Event {
    Park(int), Enter(int, nat), InvalidateLocal(int), Evict(int, Set<Entry>),
    Walk(int, nat), Install(nat, nat, Mapping), Unmap(nat, nat),
}
pub open spec fn eligible(m: Machine, i: int) -> bool {
    0 <= i < m.cpus.len()
}
pub open spec fn watched(r: Retired, e: Entry) -> bool {
    r.pages.contains(e.page) && e.frame == r.frame
}
pub open spec fn origins(c: Cpu, r: Retired) -> bool {
    forall|e: Entry| #[trigger] c.tlb.contains(e) && watched(r, e) ==>
        e.asid == Some(r.old_asid) && !c.invalidated
}
pub open spec fn permissions(m: Machine, r: Retired) -> bool {
    forall|k: (nat, nat)| #[trigger] m.table.contains_key(k) && r.pages.contains(k.1) ==>
        m.table[k].frame != r.frame
}
pub open spec fn safe_cpu(c: Cpu, r: Retired) -> bool {
    origins(c, r) && (c.user == Some(r.old_asid) ==> c.invalidated)
}
pub open spec fn protected(m: Machine, r: Retired) -> bool {
    permissions(m, r) &&
    forall|i: int| eligible(m, i) ==> safe_cpu(#[trigger] m.cpus[i], r)
}
pub open spec fn tags_match(e: Entry, a: nat) -> bool { e.asid.is_none() || e.asid == Some(a) }
pub open spec fn can_translate(m: Machine, i: int, page: nat, frame: nat) -> bool {
    let c = m.cpus[i];
    c.user.is_some() && {
        let a = c.user.unwrap();
        (exists|e: Entry| #[trigger] c.tlb.contains(e) && e.page == page && e.frame == frame && tags_match(e, a))
        || (m.table.contains_key((a, page)) && m.table[(a, page)].frame == frame)
    }
}
// Either a published PTE or a matching local cache entry can serve a lookup.
pub proof fn no_translation(m: Machine, r: Retired, i: int, page: nat)
    requires protected(m, r), eligible(m, i), r.pages.contains(page)
    ensures !can_translate(m, i, page, r.frame)
{
    let c = m.cpus[i];
    assert(safe_cpu(c, r));
    if c.user.is_some() {
        let a = c.user.unwrap();
        assert forall|e: Entry| #[trigger] c.tlb.contains(e) && e.page == page && e.frame == r.frame
            implies !tags_match(e, a) by { assert(watched(r, e)); }
    }
}
pub open spec fn running(m: Machine, i: int) -> bool {
    eligible(m, i) && m.cpus[i].user.is_some()
}
pub open spec fn admitted(m: Machine, r: Retired, x: Event) -> bool {
    match x {
        Event::Park(i) | Event::InvalidateLocal(i) | Event::Evict(i, _) => eligible(m, i),
        Event::Enter(i, a) => eligible(m, i) && (a == r.old_asid ==> m.cpus[i].invalidated),
        Event::Walk(i, _) => running(m, i),
        Event::Install(_, p, v) => r.pages.contains(p) ==> v.frame != r.frame,
        Event::Unmap(_, _) => true,
    }
}
pub open spec fn cached(a: nat, p: nat, v: Mapping) -> Entry {
    Entry {page: p, frame: v.frame, asid: if v.global {None} else {Some(a)}}
}
pub open spec fn update(m: Machine, i: int, c: Cpu) -> Machine {
    Machine { cpus: m.cpus.update(i, c), ..m }
}
pub open spec fn step(m: Machine, x: Event) -> Machine {
    match x {
        Event::Park(i) => update(m, i, Cpu { user: None, ..m.cpus[i] }),
        Event::Enter(i, a) => update(m, i, Cpu { user: Some(a), ..m.cpus[i] }),
        Event::InvalidateLocal(i) => update(m, i, Cpu { tlb: Set::empty(), invalidated: true, ..m.cpus[i] }),
        Event::Evict(i, removed) => update(m, i, Cpu { tlb: m.cpus[i].tlb.difference(removed), ..m.cpus[i] }),
        Event::Walk(i, p) => {
            let c = m.cpus[i];
            let a = c.user.unwrap();
            if m.table.contains_key((a, p)) {
                update(m, i, Cpu { tlb: c.tlb.insert(cached(a, p, m.table[(a, p)])), ..c })
            } else {m}
        },
        Event::Install(a, p, v) => Machine { table: m.table.insert((a, p), v), ..m },
        Event::Unmap(a, p) => Machine { table: m.table.remove((a, p)), ..m },
    }
}
pub proof fn replace_cpu(m: Machine, r: Retired, i: int, c: Cpu)
    requires protected(m, r), eligible(m, i), safe_cpu(c, r)
    ensures protected(update(m, i, c), r)
{
    assert forall|j: int| eligible(update(m, i, c), j) implies safe_cpu(#[trigger] update(m, i, c).cpus[j], r) by {
        if i != j {
            assert(m.cpus[j] == update(m, i, c).cpus[j]);
        }
    }
}
pub proof fn preserves(m: Machine, r: Retired, x: Event)
    requires protected(m, r), admitted(m, r, x)
    ensures protected(step(m, x), r)
{
    match x {
        Event::Park(i) => replace_cpu(m, r, i, Cpu { user: None, ..m.cpus[i] }),
        Event::Enter(i, a) => replace_cpu(m, r, i, Cpu { user: Some(a), ..m.cpus[i] }),
        Event::InvalidateLocal(i) => replace_cpu(m, r, i, Cpu { tlb: Set::empty(), invalidated: true, ..m.cpus[i] }),
        Event::Evict(i, removed) => replace_cpu(m, r, i, Cpu { tlb: m.cpus[i].tlb.difference(removed), ..m.cpus[i] }),
        Event::Walk(i, p) => {
            let c = m.cpus[i];
            let a = c.user.unwrap();
            if m.table.contains_key((a, p)) {
                let e = cached(a, p, m.table[(a, p)]);
                assert(!watched(r, e));
                replace_cpu(m, r, i, Cpu { tlb: c.tlb.insert(e), ..c });
            }
        },
        Event::Install(a, p, v) => {
            let post = step(m, x);
            assert forall|k: (nat, nat)| #[trigger] post.table.contains_key(k) && r.pages.contains(k.1)
                implies post.table[k].frame != r.frame by {
                if k != (a, p) { assert(m.table.contains_key(k)); }
            }
        },
        Event::Unmap(a, p) => {},
    }
}
pub open spec fn run(m: Machine, xs: Seq<Event>) -> Machine decreases xs.len() {
    if xs.len() == 0 { m } else { step(run(m, xs.drop_last()), xs.last()) }
}
pub open spec fn legal(m: Machine, r: Retired, xs: Seq<Event>) -> bool decreases xs.len() {
    xs.len() == 0 || (legal(m, r, xs.drop_last()) && admitted(run(m, xs.drop_last()), r, xs.last()))
}
// Search only the reached prefix for completion on this CPU.
pub open spec fn local_flush(xs: Seq<Event>, cpu: int) -> bool {
    exists|i: int| 0 <= i<xs.len() && #[trigger] xs[i] == Event::InvalidateLocal(cpu)
}
pub proof fn stopped(m: Machine, r: Retired, xs: Seq<Event>, i: int, page: nat)
    requires protected(m, r), legal(m, r, xs), eligible(m, i), r.pages.contains(page)
    ensures protected(run(m, xs), r), run(m, xs).cpus.len() == m.cpus.len(),
        !can_translate(run(m, xs), i, page, r.frame),
        run(m, xs).cpus[i].invalidated == (m.cpus[i].invalidated || local_flush(xs, i))
    decreases xs.len()
{
    if xs.len()>0 {
        let before = xs.drop_last();
        let x = xs.last();
        let pre = run(m, before);
        stopped(m, r, before, i, page);
        preserves(pre, r, x);
        assert(local_flush(xs, i) == (local_flush(before, i) || x == Event::InvalidateLocal(i))) by {
            if local_flush(before, i) {
                let j = choose|j: int| 0 <= j<before.len() && #[trigger] before[j] == Event::InvalidateLocal(i);
                assert(xs[j] == before[j]);
            }
            if local_flush(xs, i) {
                let j = choose|j: int| 0 <= j<xs.len() && #[trigger] xs[j] == Event::InvalidateLocal(i);
                if j<before.len() { assert(before[j] == xs[j]); } else { assert(j == xs.len()-1); }
            }
        }
        match x {
            Event::Park(k) | Event::Enter(k, _) | Event::InvalidateLocal(k) | Event::Evict(k, _)
                | Event::Walk(k, _) => { if k != i { assert(step(pre, x).cpus[i] == pre.cpus[i]); } },
            _ => {},
        }
    }
    no_translation(run(m, xs), r, i, page);
}

// No initial credit for a flush. CPUs still executing the old user ASID
// must have left user mode before this cut can apply.
pub open spec fn initial(m: Machine, r: Retired) -> bool {
    permissions(m, r) &&
    forall|i: int| eligible(m, i) ==> {
        let c = #[trigger] m.cpus[i];
        !c.invalidated && c.user != Some(r.old_asid) &&
        forall|e: Entry| #[trigger] c.tlb.contains(e) && watched(r, e) ==> e.asid == Some(r.old_asid)
    }
}
pub proof fn legal_prefix(m: Machine, r: Retired, xs: Seq<Event>, n: int)
    requires legal(m, r, xs), 0 <= n <= xs.len()
    ensures legal(m, r, xs.take(n))
    decreases xs.len()
{
    if n<xs.len() {
        legal_prefix(m, r, xs.drop_last(), n);
        assert(xs.take(n) =~= xs.drop_last().take(n));
    } else { assert(xs.take(n) =~= xs); }
}
pub proof fn read_at_any_prefix(m: Machine, r: Retired, xs: Seq<Event>, n: int, i: int, p: nat)
    requires initial(m, r), legal(m, r, xs), 0 <= n <= xs.len(), eligible(m, i), r.pages.contains(p)
    ensures !can_translate(run(m, xs.take(n)), i, p, r.frame),
        run(m, xs.take(n)).cpus[i].user == Some(r.old_asid) ==> local_flush(xs.take(n), i)
{
    assert forall|j: int| eligible(m, j) implies safe_cpu(#[trigger] m.cpus[j], r) by {}
    legal_prefix(m, r, xs, n);
    stopped(m, r, xs.take(n), i, p);
}
// Instantiating pages with the entire virtual address space requires checking
// every alias in the incoming tables and participating TLBs at the initial cut.
pub proof fn all_cpus_after_stop(m: Machine, r: Retired, xs: Seq<Event>, n: int)
    requires initial(m, r), legal(m, r, xs), 0 <= n <= xs.len()
    ensures forall|i: int, p: nat| eligible(m, i) && r.pages.contains(p)
 ==> !#[trigger] can_translate(run(m, xs.take(n)), i, p, r.frame)
{
    assert forall|i: int, p: nat| eligible(m, i) && r.pages.contains(p)
        implies !#[trigger] can_translate(run(m, xs.take(n)), i, p, r.frame) by {
        read_at_any_prefix(m, r, xs, n, i, p);
    }
}

pub proof fn two_processor_examples(p: nat, f: nat, old: nat, new: nat)
    requires old != new
{
    let r = Retired { old_asid: old, frame: f, pages: set![p]};
    let e = Entry { page: p, frame: f, asid: Some(old)};
    let c = Cpu { user: None, tlb: set![e], invalidated: false};
    let m = Machine { cpus: seq![c, c], table: Map::empty()};
    assert(initial(m, r));
    let xs = seq![Event::InvalidateLocal(0), Event::Enter(0, old), Event::Enter(1, new)];
    assert(legal(m, r, xs)) by {reveal_with_fuel(legal, 5);reveal_with_fuel(run, 5); }
    read_at_any_prefix(m, r, xs, 3, 0, p);
    read_at_any_prefix(m, r, xs, 3, 1, p);
    let post = run(m, xs);
    assert(post.cpus[1].tlb.contains(e)) by {reveal_with_fuel(run, 5); }
    assert(!admitted(post, r, Event::Enter(1, old))) by {reveal_with_fuel(run, 5); }
    let wrong = step(post, Event::Enter(1, old));
    assert(wrong.cpus[1].tlb.contains(e));
    assert(can_translate(wrong, 1, p, f));
    let alias = Event::Install(new, p, Mapping { global: false, frame: f});
    assert(!admitted(post, r, alias));
    assert(can_translate(step(post, alias), 1, p, f)) by {reveal_with_fuel(run, 5); }
    let global = Entry { asid: None, ..e };
    let global_cpu = Cpu { tlb: set![global], user: Some(new), ..c };
    let global_machine = update(m, 1, global_cpu);
    assert(global_machine.cpus[1].tlb.contains(global));
    assert(can_translate(global_machine, 1, p, f));
}
}
fn main() {}
