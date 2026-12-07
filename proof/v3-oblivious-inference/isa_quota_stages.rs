//! Price a trace-level quota with the independently established native stage capacity.
use super::*;
use crate::{generate_instruction_count as gen,retired_epoch::{self as ep,prepare::dispatch},
    host_counter_partition::service_floor::residual::{self,grants as service}};
use dispatch::deployed as tok;
use vstd::prelude::*;
verus! {
pub open spec fn capture<D>(b:ep::Capture,t:ep::Task,r:Seq<Row<D>>)->ep::Capture {
    ep::Capture{runs:runs(r),client:Some(ep::ClientTrace{thread:t,pcs:pcs(r)}),..b}
}
proof fn local_join<D>(t:ep::Task,a:Seq<Row<D>>,b:Seq<Row<D>>)
    ensures local_pcs(t,a+b)==local_pcs(t,a)+local_pcs(t,b),work(t,a+b)==work(t,a)+work(t,b),
    decreases a.len(),
{
    if a.len()>0 {
        let x=a.first();let tail=a.skip(1);assert(a =~= seq![x]+tail);
        assert(a+b =~= seq![x]+(tail+b));prepend(x,tail,t);prepend(x,tail+b,t);
        local_join(t,tail,b);
        let pc=x.instructions.map(|_,v:(u64,D)|v.0);
        assert((pc+local_pcs(t,tail))+local_pcs(t,b) =~= pc+(local_pcs(t,tail)+local_pcs(t,b)));
    } else {assert(a+b =~= b);assert(local_pcs(t,a)+local_pcs(t,b) =~= local_pcs(t,b));}
}
proof fn raw<D>(reg:ep::Registry,t:ep::Task,r:Seq<Row<D>>)
    requires reg(t) is Client,valid(t,r),
    ensures ep::authenticated::events(reg,runs(r),t,pcs(r))==local_pcs(t,r),
        local_pcs(t,r).len()==work(t,r),
    decreases r.len(),
{
    if r.len()>0 {
        let a=r.drop_last();let x=r.last();let one=seq![x];
        assert(r =~= a+one);assert(runs(r).drop_last() =~= runs(a));assert(pcs(r).drop_last() =~= pcs(a));
        assert(runs(r).last()==x.run && pcs(r).last()==x.instructions.map(|_,v:(u64,D)|v.0));
        assert forall|i:int| 0<=i<a.len() implies #[trigger] a[i]==r[i] by {}
        raw(reg,t,a);local_join(t,a,one);let empty:Seq<Row<D>>=seq![];
        assert(one =~= seq![x]+empty);prepend(x,empty,t);assert(r[r.len()-1]==x);
        reveal_with_fuel(local_pcs,2);reveal_with_fuel(work,2);
    }
}
pub proof fn tokenizer<D>(reg:ep::Registry,b:ep::Capture,p:dispatch::Prefix,r:Seq<Row<D>>,q:nat)
    requires tok::grant::complete(reg,b,p),b==capture(b,b.client.unwrap().thread,r),
    ensures ({
        let t=b.client.unwrap().thread;let s=cut(t,q,r);let head=capture(b,t,s.head);
        let n=allowance(q,tok::grant::length(p.vector));
        &&& work(t,r)==tok::grant::length(p.vector)
        &&& tok::grant::funded(head,tok::grant::length(p.vector),q)
        &&& tok::accepted(reg,head,tok::clip(p,n)) && ep::authenticated::raw(reg,head).len()==n
        &&& events(s.head)+events(s.tail)==events(r) && work(t,s.tail)+n==tok::grant::length(p.vector)
    }),
{
    let t=b.client.unwrap().thread;let s=cut(t,q,r);let head=capture(b,t,s.head);
    assert forall|i:int| 0<=i<r.len() && on(t,(#[trigger] r[i]).run) implies r[i].instructions.len()==r[i].run.n by {
        assert(b.runs[i]==r[i].run);
        assert(b.client.unwrap().pcs[i].len()==r[i].instructions.len());
    }
    tok::grant::capacity(reg,b,p);raw(reg,t,r);let cap=work(t,r);let n=allowance(q,cap);
    observe(t,ep::Role::Client,r,cap,q);
    assert(only(t,ep::Role::Client) =~= tok::grant::only(t));
    raw(reg,t,s.head);
    assert forall|i:int| 0<=i<head.runs.len() && ep::included(reg,#[trigger] head.runs[i]) && head.runs[i].task==t
        implies head.client.unwrap().pcs[i].len()==head.runs[i].n by {assert(head.runs[i]==s.head[i].run);}
    let pc=ep::authenticated::raw(reg,b);let kept=ep::authenticated::raw(reg,head);
    tok::clipped(p,n);assert(kept =~= pc.take(n as int));
    assert forall|i:int| 0<=i<kept.len() implies (#[trigger] kept[i])==pc[i] by {}
}
// On the service side the decoded payloads may carry private data and PCs.
// The complete enrolled native invocation supplies its capacity independently.
proof fn classes<D>(p:service::Provider,r:Seq<Row<D>>)
    requires service::closed(p,runs(r)),
    ensures residual::sub(service::only(p.inv.task),runs(r))==work(p.inv.task,r),
    decreases r.len(),
{
    if r.len()>0 {
        let a=r.drop_last();let x=r.last();let t=p.inv.task;
        assert(r =~= a+seq![x]);assert(runs(r).drop_last() =~= runs(a));assert(runs(r).last()==x.run);
        assert forall|i:int| 0<=i<runs(a).len() implies (#[trigger] runs(a)[i])==runs(r)[i] by {}
        classes(p,a);local_join(t,a,seq![x]);let empty:Seq<Row<D>>=seq![];
        assert(seq![x] =~= seq![x]+empty);prepend(x,empty,t);
        assert(runs(r)[runs(r).len()-1]==x.run);reveal_with_fuel(work,2);
    }
}
pub open spec fn labeled(p:service::Provider,x:ep::Run)->bool {
    &&& x.user_mode ==> crate::two_guest_retirement::member(p.d,p.h,x.task).is_some()
    &&& on(p.inv.task,x) ==> x.worker_invocation==Some(p.inv.number) && residual::generator(x.component)
}
pub open spec fn labels<D>(p:service::Provider,r:Seq<Row<D>>)->bool {
    forall|i:int| 0<=i<r.len() ==> labeled(p,(#[trigger] r[i]).run)
}
proof fn labels_head<D>(p:service::Provider,x:Row<D>,r:Seq<Row<D>>)
    requires labeled(p,x.run),labels(p,r),
    ensures labels(p,seq![x]+r),
{
    let all=seq![x]+r;
    assert forall|i:int| 0<=i<all.len() implies labeled(p,(#[trigger] all[i]).run) by {
        if i>0 {assert(all[i]==r[i-1]);}
    }
}
proof fn stage_labels<D>(p:service::Provider,r:Seq<Row<D>>,q:nat)
    requires labels(p,r),
    ensures labels(p,cut(p.inv.task,q,r).head),labels(p,cut(p.inv.task,q,r).tail),
    decreases r.len(),
{
    if q>0 && r.len()>0 {
        let t=p.inv.task;let x=r.first();let rest=r.skip(1);let n=if on(t,x.run) {x.run.n} else {0};
        assert forall|i:int| 0<=i<rest.len() implies (#[trigger] rest[i])==r[i+1] by {}
        assert(x==r[0]);
        if q<n {
            labels_head(p,part(x,q as int,n as int),rest);
            let a=part(x,0,q as int);let empty:Seq<Row<D>>=seq![];
            labels_head(p,a,empty);assert(seq![a] =~= seq![a]+empty);
        } else {
            stage_labels(p,rest,(q-n) as nat);
            labels_head(p,x,cut(t,(q-n) as nat,rest).head);
        }
    }
}
pub proof fn generation<D>(p:service::Provider,v:ep::Capture,r:Seq<Row<D>>,q:nat)
    requires v.runs==runs(r),valid(p.inv.task,r),service::closed(p,v.runs),v.worker_scope==Some(p.inv),
        residual::measured(service::only(p.inv.task),v),v.cut.service==gen::whole(),
        v.cut.step==(gen::StepOffsets{begin:0,end:0}),
    ensures ({
        let t=p.inv.task;let s=cut(t,q,r);
        &&& work(t,r)==service::FULL && service::funded(p,runs(s.head),0,q)
        &&& service::closed(p,runs(s.head)) && service::closed(p,runs(s.tail))
        &&& crate::two_guest_retirement::physical(p.d,p.h,runs(s.head))==
            Some(service::other(p,runs(s.head))+allowance(q,service::FULL as nat))
        &&& work(t,s.head)==allowance(q,service::FULL as nat)
        &&& events(s.head)+events(s.tail)==events(r) && work(t,s.tail)+work(t,s.head)==service::FULL
    }),
{
    let t=p.inv.task;classes(p,r);
    crate::worker_instruction_count::projected_window(v.cut.worker,v.cut.service,v.cut.step);
    gen::split_children(v.cut.service,v.cut.step);service::capacity();
    observe(t,ep::Role::Service,r,work(t,r),q);
    assert(only(t,ep::Role::Service) =~= service::only(t));
    assert forall|i:int| 0<=i<r.len() implies labeled(p,(#[trigger] r[i]).run) by {assert(v.runs[i]==r[i].run);}
    stage_labels(p,r,q);let s=cut(t,q,r);
    assert forall|i:int| 0<=i<runs(s.head).len() implies labeled(p,#[trigger] runs(s.head)[i]) by {
        assert(runs(s.head)[i]==s.head[i].run);
    }
    assert forall|i:int| 0<=i<runs(s.tail).len() implies labeled(p,#[trigger] runs(s.tail)[i]) by {
        assert(runs(s.tail)[i]==s.tail[i].run);
    }
    service::cut(p,runs(s.head),0,q);
}
}
