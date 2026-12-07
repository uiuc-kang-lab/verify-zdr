//! A common ISA-observed cut for two independently metered guest workers.
use super::*;
use crate::{retirement_budget::isa,host_counter_partition::service_floor::residual as svc,generate_instruction_count as gen};
use vstd::prelude::*;
verus! {
// Each event is an actual retired instruction with its tagged data. The
// observation coordinate can fall inside any original variable-length ISA row.
pub type Event<D>=(ep::Run,u64,D);
pub open spec fn unit<D>(e:Seq<Event<D>>)->bool {
    forall|i:int| 0<=i<e.len() ==> (#[trigger] e[i]).0.n==1
}
pub open spec fn local<D>(t:ep::Task,e:Seq<Event<D>>)->Seq<Event<D>> decreases e.len() {
    if e.len()==0 {seq![]} else {let tail=local(t,e.skip(1));let x=e.first();
        if isa::on(t,x.0) {seq![x]+tail} else {tail}}
}
proof fn cons<D>(t:ep::Task,x:Event<D>,e:Seq<Event<D>>)
    ensures ({
        let all=seq![x]+e;
        &&& all.first()==x && all.skip(1)==e
        &&& local(t,all)==if isa::on(t,x.0) {seq![x]+local(t,e)} else {local(t,e)}
    }),
{assert((seq![x]+e).skip(1) =~= e);}
proof fn joined<D>(t:ep::Task,a:Seq<Event<D>>,b:Seq<Event<D>>)
    ensures local(t,a+b)==local(t,a)+local(t,b),
    decreases a.len(),
{
    if a.len()>0 {
        let x=a.first();let tail=a.skip(1);assert(a =~= seq![x]+tail);
        assert(a+b =~= seq![x]+(tail+b));cons(t,x,tail);cons(t,x,tail+b);joined(t,tail,b);
        assert((seq![x]+local(t,tail))+local(t,b) =~= seq![x]+(local(t,tail)+local(t,b)));
    } else {assert(a+b =~= b);assert(local(t,a)+local(t,b) =~= local(t,b));}
}
proof fn uniform<D>(t:ep::Task,e:Seq<Event<D>>,keep:bool)
    requires forall|i:int| 0<=i<e.len() ==> isa::on(t,(#[trigger] e[i]).0)==keep,
    ensures local(t,e)==if keep {e} else {seq![]},
    decreases e.len(),
{
    if e.len()>0 {
        let tail=e.skip(1);assert(e.first()==e[0]);
        assert forall|i:int| 0<=i<tail.len() implies (#[trigger] tail[i])==e[i+1] by {}
        uniform(t,tail,keep);assert(seq![e.first()]+tail =~= e);
    }
}
pub proof fn isa_count<D>(t:ep::Task,r:Seq<isa::Row<D>>)
    requires isa::valid(t,r),
    ensures local(t,isa::events(r)).len()==isa::work(t,r),unit(isa::events(r)),
    decreases r.len(),
{
    if r.len()>0 {
        let x=r.first();let rest=r.skip(1);let a=isa::tag(x);let b=isa::events(rest);
        assert(x==r[0]);
        assert forall|i:int| 0<=i<rest.len() implies (#[trigger] rest[i])==r[i+1] by {}
        isa_count(t,rest);joined(t,a,b);
        assert forall|i:int| 0<=i<a.len() implies isa::on(t,(#[trigger] a[i]).0)==isa::on(t,x.run) by {}
        uniform(t,a,isa::on(t,x.run));
        assert forall|i:int| 0<=i<(a+b).len() implies (#[trigger] (a+b)[i]).0.n==1 by {
            if i<a.len() {assert((a+b)[i]==a[i]);} else {assert((a+b)[i]==b[i-a.len()]);}
        }
    }
}
// Return the earliest common stop. A further retirement by a worker whose
// allowance is already spent makes every later stop infeasible.
pub open spec fn find<D>(e:Seq<Event<D>>,t:ep::Task,s:ep::Task,a:nat,b:nat)->Option<nat>
    decreases e.len(),
{
    if a==0 && b==0 {Some(0)} else if e.len()==0 {None} else {
        let x=e.first().0;let dt=if isa::on(t,x) {1nat} else {0};
        let ds=if isa::on(s,x) {1nat} else {0};
        if a<dt || b<ds {None} else {
            match find(e.skip(1),t,s,(a-dt) as nat,(b-ds) as nat) {Some(k)=>Some(1+k),None=>None}
        }
    }
}
pub open spec fn amounts<D>(e:Seq<Event<D>>,t:ep::Task,s:ep::Task,k:nat)->(nat,nat) {
    (local(t,e.take(k as int)).len(),local(s,e.take(k as int)).len())
}
proof fn point<D>(e:Seq<Event<D>>,t:ep::Task,s:ep::Task,k:nat)
    requires 0<k<=e.len(),
    ensures ({
        let next=amounts(e.skip(1),t,s,(k-1) as nat);let x=e.first().0;
        amounts(e,t,s,k)==(next.0+(if isa::on(t,x) {1nat} else {0}),
                            next.1+(if isa::on(s,x) {1nat} else {0}))
    }),
{
    let tail=e.skip(1).take(k as int-1);assert(e.take(k as int) =~= seq![e.first()]+tail);
    cons(t,e.first(),tail);cons(s,e.first(),tail);
}
pub proof fn earliest<D>(e:Seq<Event<D>>,t:ep::Task,s:ep::Task,a:nat,b:nat)
    ensures ({
        let c=find(e,t,s,a,b);
        &&& c.is_some() ==> c.unwrap()<=e.len() && amounts(e,t,s,c.unwrap())==(a,b)
        &&& forall|k:nat| k<=e.len() && #[trigger] amounts(e,t,s,k)==(a,b) ==> c.is_some() && c.unwrap()<=k
    }),
    decreases e.len(),
{
    let c=find(e,t,s,a,b);
    let tail=e.skip(1);let x=e.first().0;let dt=if isa::on(t,x) {1nat} else {0};let ds=if isa::on(s,x) {1nat} else {0};
    if (a>0 || b>0) && e.len()>0 && a>=dt && b>=ds {
        let child=find(tail,t,s,(a-dt) as nat,(b-ds) as nat);
        earliest(tail,t,s,(a-dt) as nat,(b-ds) as nat);
        if child.is_some() {point(e,t,s,1+child.unwrap());}
    }
    assert forall|k:nat| k<=e.len() && #[trigger] amounts(e,t,s,k)==(a,b) implies c.is_some() && c.unwrap()<=k by {
        if (a>0 || b>0) && k>0 {point(e,t,s,k);}
    }
}
// A recorded stop may follow the earliest realizing boundary while both
// workers are idle. Other guest and host retirements in that gap remain charged.
pub open spec fn boundary<D>(e:Seq<Event<D>>,t:ep::Task,s:ep::Task,a:nat,b:nat,k:nat)->bool {
    match find(e,t,s,a,b) {
        None=>false,Some(first)=>first<=k<=e.len() && forall|i:int| first<=i<k ==>
            !isa::on(t,(#[trigger] e[i]).0) && !isa::on(s,e[i].0)
    }
}
pub proof fn at_boundary<D>(e:Seq<Event<D>>,t:ep::Task,s:ep::Task,a:nat,b:nat,k:nat)
    requires boundary(e,t,s,a,b,k),
    ensures amounts(e,t,s,k)==(a,b),
{
    earliest(e,t,s,a,b);let first=find(e,t,s,a,b).unwrap();
    let pre=e.take(first as int);let idle=e.subrange(first as int,k as int);
    assert(e.take(k as int) =~= pre+idle);
    assert forall|i:int| 0<=i<idle.len() implies !isa::on(t,(#[trigger] idle[i]).0) && !isa::on(s,idle[i].0)
        by {assert(idle[i]==e[first+i]);}
    uniform(t,idle,false);uniform(s,idle,false);joined(t,pre,idle);joined(s,pre,idle);
}
proof fn empty_local<D>(e:Seq<Event<D>>,t:ep::Task)
    requires local(t,e).len()==0,
    ensures forall|i:int| 0<=i<e.len() ==> !isa::on(t,(#[trigger] e[i]).0),
    decreases e.len(),
{
    if e.len()>0 {
        let x=e.first();let tail=e.skip(1);assert(e =~= seq![x]+tail);cons(t,x,tail);
        empty_local(tail,t);
        assert forall|i:int| 0<=i<e.len() implies !isa::on(t,(#[trigger] e[i]).0) by {
            if i>0 {assert(e[i]==tail[i-1]);} else {assert(e[i]==x);}
        }
    }
}
pub proof fn characterization<D>(e:Seq<Event<D>>,t:ep::Task,s:ep::Task,k:nat,a:nat,b:nat)
    requires k<=e.len(),
    ensures boundary(e,t,s,a,b,k)==(amounts(e,t,s,k)==(a,b)),
{
    if boundary(e,t,s,a,b,k) {at_boundary(e,t,s,a,b,k);}
    if amounts(e,t,s,k)==(a,b) {
        earliest(e,t,s,a,b);let first=find(e,t,s,a,b).unwrap();
        let pre=e.take(first as int);let after=e.subrange(first as int,k as int);
        assert(e.take(k as int) =~= pre+after);joined(t,pre,after);joined(s,pre,after);
        empty_local(after,t);empty_local(after,s);
        assert forall|i:int| first<=i<k implies !isa::on(t,(#[trigger] e[i]).0) && !isa::on(s,e[i].0) by {
            assert(e[i]==after[i-first]);
        }
    }
}
proof fn funded<D>(rows:Seq<isa::Row<D>>,t:ep::Task,role:ep::Role,cap:nat,q:nat)
    requires !(role is External),isa::work(t,rows)==budget::allowance(q,cap),
    ensures granted(t,role,cap,q,isa::runs(rows)),
    decreases rows.len(),
{
    if rows.len()>0 {
        let x=rows.first().run;let tail=rows.skip(1);
        assert(isa::runs(rows).first()==x);assert(isa::runs(rows).skip(1) =~= isa::runs(tail));
        if isa::on(t,x) {
            assert(seq![cap].update(0,(cap-x.n) as nat) =~= seq![(cap-x.n) as nat]);
            funded(tail,t,role,(cap-x.n) as nat,(q-x.n) as nat);
        } else {funded(tail,t,role,cap,q);}
    } else {reveal_with_fuel(budget::exhausted,2);}
}
pub open spec fn complete_rows<D>(r:Seq<isa::Row<D>>)->bool {
    forall|i:int| 0<=i<r.len() && (#[trigger] r[i]).run.user_mode ==> r[i].instructions.len()==r[i].run.n
}
// previously consumed instructions are sliced out of the full authenticated
// stage once. The remaining interval can begin anywhere in that stage.
pub open spec fn suffix<D>(t:ep::Task,stage:Seq<isa::Row<D>>,past:nat)->Seq<isa::Row<D>> {
    isa::cut(t,past,stage).tail
}
pub open spec fn matches<D>(t:ep::Task,seen:Seq<Event<D>>,stage:Seq<isa::Row<D>>)->bool {
    let a=local(t,seen);let b=local(t,isa::events(stage));
    a.len()<=b.len() && a==b.take(a.len() as int)
}
proof fn matched_cut<D>(t:ep::Task,role:ep::Role,seen:Seq<Event<D>>,stage:Seq<isa::Row<D>>,q:nat)
    requires !(role is External),isa::valid(t,stage),matches(t,seen,stage),
        local(t,seen).len()==budget::allowance(q,isa::work(t,stage)),
    ensures local(t,seen)==local(t,isa::events(isa::cut(t,q,stage).head)),
{
    let p=isa::cut(t,q,stage);let a=isa::events(p.head);let b=isa::events(p.tail);
    isa::observe(t,role,stage,isa::work(t,stage),q);isa_count(t,p.head);joined(t,a,b);
    assert((local(t,a)+local(t,b)).take(local(t,a).len() as int) =~= local(t,a));
}
pub open spec fn aligned<D>(d:scope::Domains,t:ep::Task,s:ep::Task,
    clock:Seq<Event<D>>,lo:nat,hi:nat,tokenizer:Seq<isa::Row<D>>,generation:Seq<isa::Row<D>>,
    entries:(nat,nat),past:(nat,nat),q:ServiceRound)->bool {
    &&& scope::separated(d) && t.domain==d.recipient && s.domain==d.service
    &&& entries.0<=lo && entries.1<=lo && lo<=hi<=clock.len() && unit(clock)
    &&& local(t,clock.subrange(entries.0 as int,lo as int))==local(t,isa::events(isa::cut(t,past.0,tokenizer).head))
    &&& local(s,clock.subrange(entries.1 as int,lo as int))==local(s,isa::events(isa::cut(s,past.1,generation).head))
    &&& isa::valid(t,tokenizer) && isa::valid(s,generation)
    &&& past.0<=isa::work(t,tokenizer) && past.1<=isa::work(s,generation)
    &&& {
        let e=clock.subrange(lo as int,hi as int);
        let a=suffix(t,tokenizer,past.0);let b=suffix(s,generation,past.1);
        &&& matches(t,e,a) && matches(s,e,b)
        &&& boundary(clock.skip(lo as int),t,s,budget::allowance(q.tokenizer,isa::work(t,a)),
            budget::allowance(q.generation,isa::work(s,b)),(hi-lo) as nat)
    }
}
pub proof fn observed<D>(d:scope::Domains,t:ep::Task,s:ep::Task,
    clock:Seq<Event<D>>,lo:nat,hi:nat,tokenizer:Seq<isa::Row<D>>,generation:Seq<isa::Row<D>>,
    entries:(nat,nat),past:(nat,nat),q:ServiceRound,interval:Seq<isa::Row<D>>)
    requires aligned(d,t,s,clock,lo,hi,tokenizer,generation,entries,past,q),complete_rows(interval),
        isa::events(interval)==clock.subrange(lo as int,hi as int),
        q.other_guest==outside_guests(d,t,s,isa::runs(interval)),
    ensures ({
        let e=clock.subrange(lo as int,hi as int);let r=isa::runs(interval);
        let cap=((isa::work(t,tokenizer)-past.0) as nat,(isa::work(s,generation)-past.1) as nat);
        let a=suffix(t,tokenizer,past.0);let b=suffix(s,generation,past.1);
        &&& granted(t,ep::Role::Client,cap.0,q.tokenizer,r) && granted(s,ep::Role::Service,cap.1,q.generation,r)
        &&& local(t,clock.subrange(entries.0 as int,lo as int)).len()==past.0
        &&& local(s,clock.subrange(entries.1 as int,lo as int)).len()==past.1
        &&& local(t,e)==local(t,isa::events(isa::cut(t,q.tokenizer,a).head))
        &&& local(s,e)==local(s,isa::events(isa::cut(s,q.generation,b).head))
        &&& pmu::domain(d.recipient,r)+pmu::domain(d.service,r)==debit(cap,q).1
    }),
{
    isa::observe(t,ep::Role::Client,tokenizer,isa::work(t,tokenizer),past.0);
    isa::observe(s,ep::Role::Service,generation,isa::work(s,generation),past.1);
    isa_count(t,isa::cut(t,past.0,tokenizer).head);isa_count(s,isa::cut(s,past.1,generation).head);
    let e=clock.subrange(lo as int,hi as int);let a=suffix(t,tokenizer,past.0);let b=suffix(s,generation,past.1);
    let rest=clock.skip(lo as int);
    at_boundary(rest,t,s,budget::allowance(q.tokenizer,isa::work(t,a)),budget::allowance(q.generation,isa::work(s,b)),(hi-lo) as nat);
    assert(rest.take(hi-lo) =~= e);
    assert forall|i:int| 0<=i<e.len() implies (#[trigger] e[i])==clock[lo+i] by {}
    matched_cut(t,ep::Role::Client,e,a,q.tokenizer);matched_cut(s,ep::Role::Service,e,b,q.generation);
    let cap=(isa::work(t,a),isa::work(s,b));let r=isa::runs(interval);
    isa_count(t,interval);isa_count(s,interval);
    funded(interval,t,ep::Role::Client,cap.0,q.tokenizer);funded(interval,s,ep::Role::Service,cap.1,q.generation);
    from_grants(d,t,s,r,cap,q);
}
// Instantiate the opening capacities from the enrolled complete stages and
// their independently validated local ordinals. Only the common observed
// interval must match both stage continuations; later physical work is free.
pub proof fn deployed<D>(d:scope::Domains,reg:ep::Registry,client:ep::Capture,
    p:ep::prepare::dispatch::Prefix,worker:crate::host_counter_partition::service_floor::residual::grants::Provider,
    v:ep::Capture,physical:Seq<isa::Row<D>>,lo:nat,hi:nat,
    tokenizer:Seq<isa::Row<D>>,generation:Seq<isa::Row<D>>,entries:(nat,nat),past:(nat,nat),q:ServiceRound,interval:Seq<isa::Row<D>>)
    requires ({
        let t=client.client.unwrap().thread;let s=worker.inv.task;
        &&& ep::prepare::dispatch::deployed::grant::complete(reg,client,p)
        &&& client==isa::stages::capture(client,t,tokenizer)
        &&& v.runs==isa::runs(generation) && v.worker_scope==Some(worker.inv) && worker.d==d
        &&& svc::grants::closed(worker,v.runs) && svc::measured(svc::grants::only(s),v)
        &&& v.cut.service==gen::whole() && v.cut.step==(gen::StepOffsets{begin:0,end:0})
        &&& aligned(d,t,s,isa::events(physical),lo,hi,tokenizer,generation,entries,past,q)
        &&& complete_rows(physical) && complete_rows(interval)
        &&& isa::events(interval)==isa::events(physical).subrange(lo as int,hi as int)
        &&& q.other_guest==outside_guests(d,t,s,isa::runs(interval))
    }),
    ensures ({
        let t=client.client.unwrap().thread;let s=worker.inv.task;
        let r=isa::runs(interval);
        let caps=((ep::prepare::dispatch::deployed::grant::length(p.vector)-past.0) as nat,
                  (svc::grants::FULL-past.1) as nat);
        &&& granted(t,ep::Role::Client,caps.0,q.tokenizer,r) && granted(s,ep::Role::Service,caps.1,q.generation,r)
        &&& pmu::domain(d.recipient,r)+pmu::domain(d.service,r)==debit(caps,q).1
    }),
{
    let t=client.client.unwrap().thread;let s=worker.inv.task;
    isa::stages::tokenizer(reg,client,p,tokenizer,0);isa::stages::generation(worker,v,generation,0);
    observed(d,t,s,isa::events(physical),lo,hi,tokenizer,generation,entries,past,q,interval);
}
pub proof fn idle_window<D>(a:Event<D>,b:Event<D>,other:Event<D>)
    requires a.0.task!=b.0.task,a.0.user_mode,b.0.user_mode,
        !isa::on(a.0.task,other.0) && !isa::on(b.0.task,other.0),
    ensures ({
        let e=seq![a,other,b,other,a];let t=a.0.task;let s=b.0.task;
        &&& boundary(e,t,s,0,0,0)
        &&& boundary(e,t,s,1,0,1) && boundary(e,t,s,1,0,2)
        &&& find(e,t,s,1,1)==Some(3) && boundary(e,t,s,1,1,4)
        &&& !boundary(e,t,s,1,1,5)
    }),
{
    let e=seq![a,other,b,other,a];let t=a.0.task;let s=b.0.task;
    assert(e.skip(1) =~= seq![other,b,other,a]);assert(e.skip(1).skip(1) =~= seq![b,other,a]);
    assert(e.skip(1).skip(1).skip(1) =~= seq![other,a]);reveal_with_fuel(find,4);
    assert forall|i:int| 1<=i<2 implies !isa::on(t,(#[trigger] e[i]).0) && !isa::on(s,e[i].0) by {}
    assert forall|i:int| 3<=i<4 implies !isa::on(t,(#[trigger] e[i]).0) && !isa::on(s,e[i].0) by {}
    assert(isa::on(t,e[4].0));
}
pub proof fn incompatible<D>(a:Event<D>,b:Event<D>)
    requires a.0.task!=b.0.task,a.0.user_mode,b.0.user_mode,
    ensures ({
        let e=seq![a,a,b];let t=a.0.task;let s=b.0.task;
        &&& amounts(e,t,s,1).0==1 && amounts(e,t,s,3).1==1
        &&& find(e,t,s,1,1).is_none()
        &&& forall|k:nat| k<=3 ==> #[trigger] amounts(e,t,s,k)!=(1,1)
    }),
{
    let e=seq![a,a,b];let t=a.0.task;let s=b.0.task;
    assert(e.take(1) =~= seq![a]);assert(e.take(3) =~= e);assert(e.skip(1) =~= seq![a,b]);
    assert(seq![a,b].skip(1) =~= seq![b]);
    reveal_with_fuel(local,4);reveal_with_fuel(find,3);earliest(e,t,s,1,1);
}
}
