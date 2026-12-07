//! An instruction-quota cut of an ordered ISA retirement trace. The selection
//! consumes the actual instruction payloads and retains other tasks in order.
use super::*;
use vstd::prelude::*;
#[path="isa_quota_cursor.rs"] pub mod cursor;
#[path="isa_quota_stages.rs"] pub mod stages;
verus! {
pub struct Row<D> {
    pub run:epoch::Run,
    // D retains the instruction's actual data/memory observations, in order.
    pub instructions:Seq<(u64,D)>,
}
pub struct Split<D> {pub head:Seq<Row<D>>,pub tail:Seq<Row<D>>}
pub open spec fn only(t:epoch::Task,role:epoch::Role)->epoch::Registry {
    |q:epoch::Task|if q==t {role} else {epoch::Role::External}
}
pub open spec fn on(t:epoch::Task,r:epoch::Run)->bool {r.user_mode && r.task==t}
pub open spec fn valid<D>(t:epoch::Task,r:Seq<Row<D>>)->bool {
    forall|i:int| 0<=i<r.len() && on(t,(#[trigger] r[i]).run) ==> r[i].instructions.len()==r[i].run.n
}
pub open spec fn runs<D>(r:Seq<Row<D>>)->Seq<epoch::Run> {r.map(|_,x:Row<D>|x.run)}
pub open spec fn pcs<D>(r:Seq<Row<D>>)->Seq<Seq<u64>> {
    r.map(|_,x:Row<D>|x.instructions.map(|_,a:(u64,D)|a.0))
}
pub open spec fn work<D>(t:epoch::Task,r:Seq<Row<D>>)->nat decreases r.len() {
    if r.len()==0 {0} else {
        let x=r.first().run;work(t,r.skip(1))+if on(t,x) {x.n} else {0}
    }
}
pub open spec fn local_pcs<D>(t:epoch::Task,r:Seq<Row<D>>)->Seq<u64> decreases r.len() {
    if r.len()==0 {seq![]} else {
        let x=r.first();let tail=local_pcs(t,r.skip(1));
        if on(t,x.run) {x.instructions.map(|_,a:(u64,D)|a.0)+tail} else {tail}
    }
}
pub open spec fn part<D>(x:Row<D>,a:int,b:int)->Row<D> {
    Row{run:epoch::Run{n:(b-a) as nat,..x.run},instructions:x.instructions.subrange(a,b)}
}
pub open spec fn cut<D>(t:epoch::Task,q:nat,r:Seq<Row<D>>)->Split<D> decreases r.len() {
    if q==0 || r.len()==0 {Split{head:seq![],tail:r}} else {
        let x=r.first();let rest=r.skip(1);let n=if on(t,x.run) {x.run.n} else {0};
        if q<n {
            Split{head:seq![part(x,0,q as int)],tail:seq![part(x,q as int,n as int)]+rest}
        } else {
            let c=cut(t,(q-n) as nat,rest);Split{head:seq![x]+c.head,tail:c.tail}
        }
    }
}
// Flattening includes task lifetime, mode, component, invocation and helper
// metadata. The row's length becomes one for each individual instruction.
pub open spec fn tag<D>(x:Row<D>)->Seq<(epoch::Run,u64,D)> {
    x.instructions.map(|_,a:(u64,D)|(epoch::Run{n:1,..x.run},a.0,a.1))
}
pub open spec fn events<D>(r:Seq<Row<D>>)->Seq<(epoch::Run,u64,D)> decreases r.len() {
    if r.len()==0 {seq![]} else {tag(r.first())+events(r.skip(1))}
}
proof fn prepend<D>(x:Row<D>,r:Seq<Row<D>>,t:epoch::Task)
    ensures ({
        let all=seq![x]+r;
        &&& all.first()==x && all.skip(1)==r
        &&& events(all)==tag(x)+events(r)
        &&& local_pcs(t,all)==if on(t,x.run) {x.instructions.map(|_,a:(u64,D)|a.0)+local_pcs(t,r)} else {local_pcs(t,r)}
        &&& work(t,all)==work(t,r)+(if on(t,x.run) {x.run.n} else {0})
        &&& runs(all).first()==x.run && runs(all).skip(1)==runs(r)
        &&& valid(t,all)==(valid(t,r) && (on(t,x.run) ==> x.run.n==x.instructions.len()))
    }),
{
    let all=seq![x]+r;
    assert(all.skip(1) =~= r);
    assert(runs(all).skip(1) =~= runs(r));
    if valid(t,r) && (on(t,x.run) ==> x.run.n==x.instructions.len()) {
        assert forall|i:int| 0<=i<all.len() && on(t,(#[trigger] all[i]).run) implies
            all[i].instructions.len()==all[i].run.n by {if i>0 {assert(all[i]==r[i-1]);}}
    } else if valid(t,all) {
        assert forall|i:int| 0<=i<r.len() && on(t,(#[trigger] r[i]).run) implies
            r[i].instructions.len()==r[i].run.n by {assert(all[i+1]==r[i]);}
    }
}
proof fn singleton(n:nat,k:nat)
    requires k<=n,
    ensures seq![n].update(0,(n-k) as nat)==seq![(n-k) as nat],
        exhausted(seq![n])==(n==0),
{
    assert(seq![n].update(0,(n-k) as nat) =~= seq![(n-k) as nat]);reveal_with_fuel(exhausted,2);
}
// If the capture ends before an outstanding quota and before the independently
// known stage capacity, the model rejects it as a completed quota stop.
pub proof fn observe<D>(t:epoch::Task,role:epoch::Role,r:Seq<Row<D>>,cap:nat,q:nat)
    requires !(role is External),valid(t,r),work(t,r)<=cap,
    ensures ({
        let s=cut(t,q,r);let left=work(t,s.head);let reg=only(t,role);let roster=decoder_roster(t);
        &&& valid(t,s.head) && valid(t,s.tail)
        &&& events(s.head)+events(s.tail)==events(r)
        &&& local_pcs(t,s.head)+local_pcs(t,s.tail)==local_pcs(t,r)
        &&& left==allowance(q,work(t,r)) && left+work(t,s.tail)==work(t,r)
        &&& checked(reg,roster,seq![cap],q,runs(s.head))==(q<=work(t,r) || cap==work(t,r))
        &&& remaining(reg,roster,seq![cap],runs(s.head))==seq![(cap-left) as nat]
        &&& q>work(t,r) ==> s.head==r && s.tail.len()==0
    }),
    decreases r.len(),
{
    singleton(cap,0);
    if q>0 && r.len()>0 {
        let x=r.first();let rest=r.skip(1);assert(r =~= seq![x]+rest);prepend(x,rest,t);
        let n=if on(t,x.run) {x.run.n} else {0};
        if q<n {
            let a=part(x,0,q as int);let b=part(x,q as int,n as int);
            let empty:Seq<Row<D>>=seq![];prepend(a,empty,t);prepend(b,rest,t);
            assert(seq![a] =~= seq![a]+empty);
            assert(tag(a)+tag(b) =~= tag(x));
            let pa=a.instructions.map(|_,v:(u64,D)|v.0);
            let pb=b.instructions.map(|_,v:(u64,D)|v.0);
            let px=x.instructions.map(|_,v:(u64,D)|v.0);
            assert(pa+pb =~= px);
            assert((pa+pb)+local_pcs(t,rest) =~= pa+(pb+local_pcs(t,rest)));
            assert(pa+local_pcs(t,empty) =~= pa) by {assert(local_pcs(t,empty).len()==0);}
            assert((tag(a)+tag(b))+events(rest) =~= tag(a)+(tag(b)+events(rest)));
            singleton(cap,q);singleton((cap-q) as nat,0);
            let z=cut(t,q,r);
            assert(z.head==seq![a] && z.tail==seq![b]+rest);
            assert(events(z.head)==tag(a)) by {assert(events(empty).len()==0);assert(tag(a)+events(empty) =~= tag(a));}
            assert(work(t,z.head)==q && work(t,z.tail)==work(t,rest)+n-q);
            reveal_with_fuel(checked,2);reveal_with_fuel(remaining,2);
        } else {
            let later=cut(t,(q-n) as nat,rest);let z=cut(t,q,r);
            singleton(cap,n);
            observe(t,role,rest,(cap-n) as nat,(q-n) as nat);
            prepend(x,later.head,t);
            let px=x.instructions.map(|_,v:(u64,D)|v.0);
            assert((px+local_pcs(t,later.head))+local_pcs(t,later.tail) =~= px+(local_pcs(t,later.head)+local_pcs(t,later.tail)));
            assert((tag(x)+events(later.head))+events(later.tail) =~= tag(x)+(events(later.head)+events(later.tail)));
            assert(q>work(t,r) ==> z.head==r);
            assert(events(z.head)==tag(x)+events(later.head) && z.tail==later.tail);
            assert(work(t,z.head)==n+work(t,later.head));
        }
    }
    let s=cut(t,q,r);let left=work(t,s.head);let reg=only(t,role);let roster=decoder_roster(t);
    assert(valid(t,s.head) && valid(t,s.tail));
    assert(events(s.head)+events(s.tail) =~= events(r));
    assert(local_pcs(t,s.head)+local_pcs(t,s.tail) =~= local_pcs(t,r));
    assert(left==allowance(q,work(t,r)) && left+work(t,s.tail)==work(t,r));
    assert(checked(reg,roster,seq![cap],q,runs(s.head))==(q<=work(t,r) || cap==work(t,r)));
    assert(remaining(reg,roster,seq![cap],runs(s.head))==seq![(cap-left) as nat]);
    assert(q>work(t,r) ==> s.head==r && s.tail.len()==0);
}
// Trim any outside-only suffix before applying an oversized grant. This chooses
// the exact retirement of the stage's final instruction as its closing cut.
pub proof fn through_return<D>(t:epoch::Task,role:epoch::Role,r:Seq<Row<D>>,q:nat)
    requires !(role is External),valid(t,r),
    ensures ({
        let cap=work(t,r);let stage=cut(t,cap,r);let slot=cut(t,q,stage.head);
        &&& work(t,stage.tail)==0 && work(t,slot.head)==allowance(q,cap)
        &&& checked(only(t,role),decoder_roster(t),seq![cap],q,runs(slot.head))
        &&& events(slot.head)+events(slot.tail)+events(stage.tail)==events(r)
        &&& q>cap ==> slot.head==stage.head
    }),
{
    let cap=work(t,r);let stage=cut(t,cap,r);let slot=cut(t,q,stage.head);
    observe(t,role,r,cap,cap);observe(t,role,stage.head,cap,q);
    assert((events(slot.head)+events(slot.tail))+events(stage.tail)
        =~= events(slot.head)+(events(slot.tail)+events(stage.tail)));
}
pub proof fn next_grant<D>(t:epoch::Task,role:epoch::Role,r:Seq<Row<D>>,q:nat,
    history:Seq<nat>,outside:nat,policy:spec_fn(Seq<nat>)->nat)
    requires !(role is External),valid(t,r),
    ensures ({
        let open=work(t,r);let a=cut(t,q,r);
        let prior=if history.len()==0 {0nat} else {history.last()};
        let next=policy(history.push(prior+outside+work(t,a.head)));
        let b=cut(t,next,a.tail);let reg=only(t,role);let roster=decoder_roster(t);
        &&& checked(reg,roster,seq![open],q,runs(a.head))
        &&& checked(reg,roster,remaining(reg,roster,seq![open],runs(a.head)),next,runs(b.head))
        &&& work(t,a.head)+work(t,b.head)+work(t,b.tail)==open
        &&& events(a.head)+events(b.head)+events(b.tail)==events(r)
    }),
{
    observe(t,role,r,work(t,r),q);
    let a=cut(t,q,r);let prior=if history.len()==0 {0nat} else {history.last()};
    let next=policy(history.push(prior+outside+work(t,a.head)));
    let b=cut(t,next,a.tail);observe(t,role,a.tail,work(t,a.tail),next);
    assert((events(a.head)+events(b.head))+events(b.tail) =~= events(a.head)+(events(b.head)+events(b.tail)));
}
}
