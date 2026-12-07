//! Client instructions already retired when the kernel can copy the notice byte.
use super::*;
use tx::open::peer::cutoff as tail;
use ck::birth::notification::wait::release;
use crate::host_counter_partition as pmu;
use vstd::prelude::*;
verus! {
pub open spec fn sender(p:Task,n:Task)->ep::Registry {
    |t:Task|if t==p || t==n {ep::Role::Client} else {ep::Role::External}
}
proof fn within_domain(reg:ep::Registry,id:nat,r:Seq<Run>)
    requires forall|t:Task| !(#[trigger] reg(t) is External) ==> t.domain==id,
    ensures ep::amount(reg,r,None)<=domain(id,r),
    decreases r.len(),
{if r.len()>0 {within_domain(reg,id,r.drop_last());assert(r.last()==r[r.len()-1]);}}

proof fn domain_sum(id:nat,a:Seq<Run>,b:Seq<Run>)
    ensures domain(id,a+b)==domain(id,a)+domain(id,b),
    decreases b.len(),
{
    if b.len()>0 {
        assert((a+b).drop_last() =~= a+b.drop_last());
        assert((a+b).last()==b.last());domain_sum(id,a,b.drop_last());
    } else {assert(a+b =~= a);}
}
proof fn host_before(ts:Seq<Task>,a:Seq<Run>,b:Seq<Run>)
    ensures pmu::host_work(ts,a)<=pmu::host_work(ts,a+b),
    decreases ts.len(),
{
    if ts.len()>0 {
        pmu::exchange::joined(ts.last(),a,b);host_before(ts.drop_last(),a,b);
    }
}
// The syscall is the 113th sender instruction. The copy can precede its
// userspace return. Charge only the preceding 112 unless the cut includes it.
pub open spec fn send_floor(x:tail::Tail,p:Task,n:Task)->nat {
    if selected(sender(p,n),x.sent,n).len()>=113 {8517nat} else {8516nat}
}
pub proof fn copy<M,R,A,T>(z:game::Model<M,R,A,T>,s:game::State<M,R>,u:game::Request,a:A,coin:(bool,T),
    d:scope::Domains,h:scope::HostTree,terminal:Seq<Reading>,r:Seq<Run>,j:int,
    zero:sweeps::Samples,request:sweeps::Samples,lo:int,c:Client,prior:Seq<Run>,first:int,mid:int,
    last:int,x:tail::Tail,n:Task,k:release::Kernel,service:Option<Route>)
    requires 0<=lo<=j<=r.len(),0<=first<=mid<=last<=j,scope::separated(d),
        pmu::measured(terminal,d,h),pmu::covered(d,h,keys(terminal),r.take(j)),
        sweeps::faithful(keys(terminal),r,0,lo,zero,request),
        published(c),c.birth.creator.domain==d.recipient,c.birth.child.domain==d.recipient,n.domain==d.recipient,
        raw::records(prefix(c))==raw::records(prior+r.subrange(first,mid)),
        tail::accepted(sender(c.birth.creator,n),x,c.birth.creator,n,k),
        raw::records(tail::runs(x))==raw::records(r.subrange(mid,last)),
        selected(sender(c.birth.creator,n),x.sent,n).len()>=112,
        service matches Some(q) ==> super::super::qualified(r.take(j),d.service,j,q),
    ensures ({
        let floor=inside(c,prior)+send_floor(x,c.birth.creator,n)+sweeps::sum(keys(terminal),zero,request).low+
            (if service.is_some() {45026nat} else {0nat});
        &&& scope::physical(d,h,r.take(j)).is_some()
        &&& floor<=scope::physical(d,h,r.take(j)).unwrap()
    }),
{
    let p=c.birth.creator;let reg=sender(p,n);
    client(z,s,u,a,coin,c);
    assert(r.take(mid).subrange(first,mid) =~= r.subrange(first,mid));
    clip(c,r.take(mid),prior,first,mid);
    within_domain(local(c),d.recipient,r.take(mid));
    tail::physical(reg,x,p,n,k);
    tail::paths::creator::length();tail::paths::trampoline::length();
    tail::paths::latch::length();tail::paths::notification::length();
    assert(tail::fee(reg,x,p,n)>=send_floor(x,p,n));
    let middle=r.subrange(mid,last);
    raw::erasing_labels(reg,tail::runs(x));raw::erasing_labels(reg,middle);
    within_domain(reg,d.recipient,middle);
    assert(r.take(last) =~= r.take(mid)+middle);
    assert(r.take(j) =~= r.take(last)+r.subrange(last,j));
    domain_sum(d.recipient,r.take(mid),middle);domain_sum(d.recipient,r.take(last),r.subrange(last,j));
    assert(r.subrange(0,lo) =~= r.take(lo));assert(r.take(j) =~= r.take(lo)+r.subrange(lo,j));
    sweeps::interval(keys(terminal),r,0,lo,zero,request);
    host_before(keys(terminal),r.take(lo),r.subrange(lo,j));
    if let Some(q)=service {super::super::service(r.take(j),d.service,j,q);}
    pmu::partition(d,h,terminal,r.take(j));
}
}
