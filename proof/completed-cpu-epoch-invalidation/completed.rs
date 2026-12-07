mod translations;
use translations as tr;

verus! {
// The entered cohort is one completed serialized rollover in one guest regime.
// A token denotes an actual invocation on the indicated CPU within that cohort.
struct Tag { cycle:nat, invocation:nat }
enum Scan { Waiting, Tail(nat,nat), Completed }
enum Tick {
    Pause, Abandon(int),
    // Retirement of the helper's exclusive store, with actual success and old bit.
    Store(int,Tag,bool,bool),
    // Retirement of a relevant ordinary native instruction, in the same activation.
    Retire(int,Tag,nat),
    Other(tr::Event),
}
struct Combined { scans:Seq<Scan>, mm:tr::Machine }
spec fn tail() -> Seq<nat> {
    seq![0x6faee0nat,0x6faee4,0x6faee8,0x6faeec,0x1c2e0,0x1c2e4,0x1c2e8,0x1c2ec,0x1c2f0,0x1c2f4,0x1c2f8]
}
spec fn scan(s:Scan, x:Tick, cycle:nat, cpu:int) -> Scan {
    if s is Completed { Scan::Completed } else { match x {
        Tick::Store(c,t,success,old) if c==cpu => {
            if t.cycle==cycle && success && old { Scan::Tail(t.invocation,0) } else { Scan::Waiting }
        }
        Tick::Abandon(c) if c==cpu => Scan::Waiting,
        Tick::Retire(c,t,pc) if c==cpu => match s {
            Scan::Tail(id,k) if t.cycle==cycle && t.invocation==id && k<tail().len() && pc==tail()[k as int] =>
                if k+1==tail().len() {Scan::Completed} else {Scan::Tail(id,k+1)},
            _=>Scan::Waiting,
        },
        _=>s,
    }}
}
spec fn finishes(s:Scan,x:Tick,cycle:nat,cpu:int) -> bool {
    !(s is Completed) && scan(s,x,cycle,cpu) is Completed
}
spec fn after_tail(cpu:int,t:Tag,k:nat) -> Scan
    decreases k,
{
    if k==0 {scan(Scan::Waiting,Tick::Store(cpu,t,true,true),t.cycle,cpu)}
    else {scan(after_tail(cpu,t,(k-1) as nat),Tick::Retire(cpu,t,tail()[k as int-1]),t.cycle,cpu)}
}
proof fn actual_sequence(cpu:int,t:Tag,k:nat)
    requires k<=11,
    ensures after_tail(cpu,t,k)==if k<11 {Scan::Tail(t.invocation,k)} else {Scan::Completed},
    decreases k,
{
    if k>0 {actual_sequence(cpu,t,(k-1) as nat);}
}
proof fn interrupted_last_cpu(t:Tag,other:Tag)
    requires t.cycle!=other.cycle,
    ensures after_tail(63,t,11) is Completed,
        !(after_tail(64,t,0) is Completed),!(after_tail(64,t,10) is Completed),
        !(scan(after_tail(64,t,10),Tick::Pause,t.cycle,64) is Completed),
        !(scan(after_tail(64,t,10),Tick::Retire(64,other,0x1c2f8),t.cycle,64) is Completed),
        !(scan(Scan::Waiting,Tick::Store(64,t,true,false),t.cycle,64) is Completed),
        after_tail(64,t,11) is Completed,
{
    actual_sequence(63,t,11);actual_sequence(64,t,0);
    actual_sequence(64,t,10);actual_sequence(64,t,11);
}
spec fn increments(scans:Seq<Scan>, x:Tick, cycle:nat) -> Seq<Scan> {
    Seq::new(scans.len(),|i:int|scan(scans[i],x,cycle,i))
}
spec fn ok(b:Combined,r:tr::Retired,x:Tick) -> bool {
    match x {
        Tick::Pause => true,
        Tick::Abandon(i) | Tick::Store(i,_,_,_) | Tick::Retire(i,_,_) => tr::eligible(b.mm,i),
        Tick::Other(e) => !(e is InvalidateLocal) && tr::admitted(b.mm,r,e),
    }
}
// Only the retired final ISB of a recognized sequence emits InvalidateLocal.
spec fn cross(b:Combined,x:Tick,cycle:nat) -> Combined {
    let mm = match x {
        Tick::Retire(i,_,_) if finishes(b.scans[i],x,cycle,i) => tr::step(b.mm,tr::Event::InvalidateLocal(i)),
        Tick::Other(e) => tr::step(b.mm,e),
        _ => b.mm,
    };
    Combined{scans:increments(b.scans,x,cycle),mm}
}
spec fn inv(b:Combined,r:tr::Retired) -> bool {
    b.scans.len()==b.mm.cpus.len() && b.scans.len()<=128 && tr::protected(b.mm,r)
    && (forall|i:int| tr::eligible(b.mm,i) ==> (#[trigger] b.scans[i] is Completed)==b.mm.cpus[i].invalidated)
}
proof fn finish_cut(s:Scan,x:Tick,cycle:nat,cpu:int)
    ensures finishes(s,x,cycle,cpu) ==> (
        exists|t:Tag| x==Tick::Retire(cpu,t,0x1c2f8) && t.cycle==cycle && s==Scan::Tail(t.invocation,10)),
{
    reveal(tail);
    if let Tick::Retire(c,t,pc)=x {
        if finishes(s,x,cycle,cpu) {
            assert(exists|z:Tag| x==Tick::Retire(cpu,z,0x1c2f8) && z.cycle==cycle && s==Scan::Tail(z.invocation,10));
        }
    }
}
proof fn one_native_step(b:Combined,r:tr::Retired,x:Tick,cycle:nat)
    requires inv(b,r),ok(b,r,x),
    ensures inv(cross(b,x,cycle),r),
{
    let n=cross(b,x,cycle);
    match x {
        Tick::Retire(c,_,_) if finishes(b.scans[c],x,cycle,c) => {
            tr::preserves(b.mm,r,tr::Event::InvalidateLocal(c));
        },
        Tick::Other(e) => { tr::preserves(b.mm,r,e); },
        _=>{},
    }
    assert forall|i:int| tr::eligible(n.mm,i) implies (#[trigger] n.scans[i] is Completed)==n.mm.cpus[i].invalidated by {
        if let Tick::Other(e)=x {
            match e {tr::Event::Park(_) | tr::Event::Enter(_,_) | tr::Event::Evict(_,_) | tr::Event::Walk(_,_)=>{},_=>{}}
        }
        if finishes(b.scans[i],x,cycle,i) {finish_cut(b.scans[i],x,cycle,i);}
    }
}
spec fn traced(bs:Seq<Combined>,xs:Seq<Tick>,r:tr::Retired,cycle:nat)->bool {
    bs.len()==xs.len()+1 && inv(bs[0],r) && (forall|i:int| tr::eligible(bs[0].mm,i) ==> #[trigger] bs[0].scans[i]==Scan::Waiting)
    && (forall|j:int| 0<=j<xs.len() ==> #[trigger] ok(bs[j],r,xs[j]) && bs[j+1]==cross(bs[j],xs[j],cycle))
}
proof fn every_cut(bs:Seq<Combined>,xs:Seq<Tick>,r:tr::Retired,cycle:nat,n:nat)
    requires traced(bs,xs,r,cycle),n<=xs.len(),
    ensures inv(bs[n as int],r),
    decreases n,
{
    if n>0 {
        let j=n as int-1;
        every_cut(bs,xs,r,cycle,j as nat);
        assert(ok(bs[j],r,xs[j]));one_native_step(bs[j],r,xs[j],cycle);
    }
}
// A witness for each required instruction is a strictly earlier cut. This
// allows arbitrary suspension and unrelated work between two retirements.
spec fn prefix(xs:Seq<Tick>,n:nat,cpu:int,cycle:nat,id:nat,k:nat)->bool
    decreases k,
{
    if k==0 {
        exists|j:int| 0<=j<n && #[trigger] xs[j]==Tick::Store(cpu,Tag{cycle,invocation:id},true,true)
    } else {
        exists|j:int| 0<=j<n && #[trigger] xs[j]==Tick::Retire(cpu,Tag{cycle,invocation:id},tail()[k as int-1])
            && prefix(xs,j as nat,cpu,cycle,id,(k-1) as nat)
    }
}
proof fn widen(xs:Seq<Tick>,n:nat,m:nat,cpu:int,cycle:nat,id:nat,k:nat)
    requires n<=m,prefix(xs,n,cpu,cycle,id,k),
    ensures prefix(xs,m,cpu,cycle,id,k),
{}
proof fn part_history(bs:Seq<Combined>,xs:Seq<Tick>,r:tr::Retired,cycle:nat,n:nat,cpu:int,id:nat,k:nat)
    requires traced(bs,xs,r,cycle),n<=xs.len(),tr::eligible(bs[n as int].mm,cpu),
        bs[n as int].scans[cpu]==Scan::Tail(id,k),
    ensures k<tail().len(),prefix(xs,n,cpu,cycle,id,k),
    decreases n,
{
    if n>0 {
        let j=n as int-1;
        assert(ok(bs[j],r,xs[j]));
        every_cut(bs,xs,r,cycle,j as nat);
        assert(tr::eligible(bs[j].mm,cpu));
        let t=Tag{cycle,invocation:id};
        let prev=bs[j].scans[cpu];
        assert(scan(prev,xs[j],cycle,cpu)==Scan::Tail(id,k));
        if xs[j]==Tick::Store(cpu,t,true,true) {
            assert(k==0);
        } else if prev==Scan::Tail(id,k) {
            part_history(bs,xs,r,cycle,j as nat,cpu,id,k);
            widen(xs,j as nat,n,cpu,cycle,id,k);
        } else {
            assert(k>0 && prev==Scan::Tail(id,(k-1) as nat));
            part_history(bs,xs,r,cycle,j as nat,cpu,id,(k-1) as nat);
            assert(xs[j]==Tick::Retire(cpu,t,tail()[k as int-1]));
        }
    }
}
spec fn witnessed_end(x:Tick,old:Scan,cycle:nat,cpu:int)->bool {
    exists|t:Tag| x==Tick::Retire(cpu,t,0x1c2f8) && t.cycle==cycle && old==Scan::Tail(t.invocation,10)
}
proof fn completed_provenance(bs:Seq<Combined>,xs:Seq<Tick>,r:tr::Retired,cycle:nat,n:nat,cpu:int)
    requires traced(bs,xs,r,cycle),n<=xs.len(),tr::eligible(bs[n as int].mm,cpu),bs[n as int].scans[cpu] is Completed,
    ensures exists|j:int| 0<=j<n && #[trigger] witnessed_end(xs[j],bs[j].scans[cpu],cycle,cpu),
    decreases n,
{
    if n>0 {
        let j=n as int-1;assert(ok(bs[j],r,xs[j]));
        every_cut(bs,xs,r,cycle,j as nat);
        if bs[j].scans[cpu] is Completed {
            completed_provenance(bs,xs,r,cycle,j as nat,cpu);
        } else {
            finish_cut(bs[j].scans[cpu],xs[j],cycle,cpu);
            let t=choose|t:Tag| xs[j]==Tick::Retire(cpu,t,0x1c2f8) && t.cycle==cycle && bs[j].scans[cpu]==Scan::Tail(t.invocation,10);
            assert(witnessed_end(xs[j],bs[j].scans[cpu],cycle,cpu));
        }
    }
}
proof fn all_prior_instructions(bs:Seq<Combined>,xs:Seq<Tick>,r:tr::Retired,cycle:nat,n:nat,cpu:int)
    requires traced(bs,xs,r,cycle),n<=xs.len(),tr::eligible(bs[n as int].mm,cpu),bs[n as int].scans[cpu] is Completed,
    ensures exists|id:nat| #[trigger] prefix(xs,n,cpu,cycle,id,11),
{
    completed_provenance(bs,xs,r,cycle,n,cpu);
    let j=choose|j:int| 0<=j<n && #[trigger] witnessed_end(xs[j],bs[j].scans[cpu],cycle,cpu);
    let t=choose|t:Tag| xs[j]==Tick::Retire(cpu,t,0x1c2f8) && t.cycle==cycle && bs[j].scans[cpu]==Scan::Tail(t.invocation,10);
    let i=j as nat;
    assert(ok(bs[j],r,xs[j]));
    part_history(bs,xs,r,cycle,i,cpu,t.invocation,10);
    assert(prefix(xs,n,cpu,cycle,t.invocation,11));
}
spec fn all_completed(b:Combined)->bool {
    b.mm.cpus.len()>0 && (forall|i:int| tr::eligible(b.mm,i) ==> (#[trigger] b.scans[i]) is Completed)
}
proof fn no_retained_cpu_translation(b:Combined,r:tr::Retired,i:int,p:nat)
    requires inv(b,r),all_completed(b),tr::eligible(b.mm,i),r.pages.contains(p),
    ensures !tr::can_translate(b.mm,i,p,r.frame),!(exists|e:tr::Entry|
        #[trigger] b.mm.cpus[i].tlb.contains(e) && e.page==p && e.frame==r.frame),
{
    tr::no_translation(b.mm,r,i,p);
    assert(b.scans[i] is Completed);
    assert(b.mm.cpus[i].invalidated);
    assert forall|e:tr::Entry| #[trigger] b.mm.cpus[i].tlb.contains(e) && e.page==p && e.frame==r.frame implies false by {
        assert(tr::watched(r,e));
    }
}
// Connect the measured CPU-side condition for this named alias to the original
// #571 row transition. A separately requested revocation and stable mapping
// inventory are required. A device projection or pending transfer survives it.
proof fn cpu_ack_to_custody(b:Combined,r:tr::Retired,ledger:Row,key:Key,alias:nat,device:nat,ctl:Control, bindings:Map<(Key,nat),tr::Retired>)
    requires inv(b,r),all_completed(b),ledger.revoking.contains(Port::Cpu(alias)),
        bindings.dom().contains((key,alias)), bindings[(key,alias)]==r, key.backing==r.frame,
    ensures forall|i:int,p:nat| tr::eligible(b.mm,i) && r.pages.contains(p) ==> !#[trigger] tr::can_translate(b.mm,i,p,r.frame),
        forall|i:int,e:tr::Entry| tr::eligible(b.mm,i) && tr::watched(bindings[(key,alias)],e)
            ==> !#[trigger] b.mm.cpus[i].tlb.contains(e),
        row_ok(ctl,ledger,key,Event::RevokeAcknowledged(key,Port::Cpu(alias))),
        !row(ledger,key,Event::RevokeAcknowledged(key,Port::Cpu(alias))).live.contains(Port::Cpu(alias)),
        row(ledger,key,Event::RevokeAcknowledged(key,Port::Cpu(alias))).live.contains(Port::Device(device))==ledger.live.contains(Port::Device(device)),
        row(ledger,key,Event::RevokeAcknowledged(key,Port::Cpu(alias))).pending==ledger.pending,
{
    assert forall|i:int,p:nat| tr::eligible(b.mm,i) && r.pages.contains(p) implies !#[trigger] tr::can_translate(b.mm,i,p,r.frame) by {
        no_retained_cpu_translation(b,r,i,p);
    }
    assert forall|i:int,e:tr::Entry| tr::eligible(b.mm,i) && tr::watched(bindings[(key,alias)],e)
        implies !#[trigger] b.mm.cpus[i].tlb.contains(e) by {
        no_retained_cpu_translation(b,r,i,e.page);
    }
}
}
