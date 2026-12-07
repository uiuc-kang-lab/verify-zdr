//! Directly check the e52a client task's ELF-relative retired PCs.
use super::*;
use vstd::prelude::*;
#[path="tokenizer_public_loader.rs"]
pub mod loader;
#[path="tokenizer_grant_coupling.rs"]
pub mod grant;
verus! {
pub const START:u64=0xa8b1a0;
pub const RETURN:u64=0xa8b814;
pub const LEAF_SHIFT:u64=0x1000;
pub open spec fn translated(v:bool,k:nat)->Seq<u64> {
    pcs(v,k).map(|_,pc:u64|(pc+LEAF_SHIFT) as u64)
}
pub open spec fn application_pc(q:Seq<u64>)->bool {
    forall|i:int| 0<=i<q.len() ==> !(0xdc4ad0<=#[trigger] q[i]<0xdc9900)
}
// The row-length check uses only this deployed task's identity and PCs.
// No f955 caller/helper labels are interpreted as e52a observations.
pub open spec fn rows(reg:Registry,b:Capture)->bool {
    let t=b.client.unwrap();
    &&& b.client.is_some() && reg(t.thread) is Client && t.pcs.len()==b.runs.len()
    &&& forall|i:int| 0<=i<b.runs.len() && included(reg,#[trigger] b.runs[i]) &&
        b.runs[i].task==t.thread ==> t.pcs[i].len()==b.runs[i].n
}
proof fn count_rows(reg:Registry,r:Seq<Run>,t:Task,q:Seq<Seq<u64>>)
    requires q.len()==r.len(),forall|i:int| 0<=i<r.len() && included(reg,#[trigger] r[i])
            && r[i].task==t ==> q[i].len()==r[i].n,
    ensures amount(reg,r,None)==auth::events(reg,r,t,q).len()+auth::outside(reg,r,t,None),
    decreases r.len(),
{
    if r.len()>0 {
        let a=r.drop_last();let b=q.drop_last();
        assert forall|i:int| 0<=i<a.len() implies #[trigger] a[i]==r[i] && b[i]==q[i] by {}
        assert(r.last()==r[r.len()-1]);assert(q.last()==q[q.len()-1]);count_rows(reg,a,t,b);
    }
}
pub open spec fn schedule(p:Prefix)->bool {
    let n=calls(p);
    &&& n<=800 && application_work(p)<=game::TOKENIZER_NONLIBC && application_pc(p.application)
    &&& forall|i:int| 0<=i<n ==> application_pc(p.done[i].application) && known(p.vector,i as nat)
        && (#[trigger] p.done[i]).libc==translated(p.vector,i as nat)
    &&& if n==800 {p.current.len()==0} else {known(p.vector,n) && p.current.len()<=translated(p.vector,n).len()
        && p.current==translated(p.vector,n).take(p.current.len() as int)}
}
pub open spec fn trace(p:Prefix)->Seq<u64> {stream(p.done)+p.application+p.current}
pub open spec fn previous(p:Prefix)->Prefix {
    let last=p.done.last();
    Prefix{done:p.done.drop_last(),application:last.application,current:last.libc,..p}
}
// Split a possible continuation at any local retirement ordinal. The caller
// supplies neither the libc call number nor the offset of an interior stop.
pub open spec fn clip(p:Prefix,m:nat)->Prefix decreases p.done.len() {
    let n=stream(p.done).len();
    if m<n && p.done.len()>0 {clip(previous(p),m)} else {
        let left=(m-n) as nat;
        Prefix{application:p.application.take(if left<p.application.len() {left as int} else {p.application.len() as int}),
            current:p.current.take(if left>p.application.len() {left-p.application.len()} else {0}),..p}
    }
}
pub proof fn clipped(p:Prefix,m:nat)
    requires schedule(p),m<=trace(p).len(),
    ensures schedule(clip(p,m)),trace(clip(p,m))==trace(p).take(m as int),
        clip(p,m).vector==p.vector,m==trace(p).len() ==> clip(p,m)==p,
    decreases p.done.len(),
{
    let n=stream(p.done).len();let z=clip(p,m);
    if m<n && p.done.len()>0 {
        let pre=previous(p);
        assert(trace(pre) =~= stream(p.done));
        assert(p.done.last()==p.done[p.done.len()-1]);
        assert forall|i:int| 0<=i<pre.done.len() implies
            (#[trigger] pre.done[i])==p.done[i] by {}
        assert(pre.current =~= translated(p.vector,calls(pre)).take(pre.current.len() as int));
        clipped(pre,m);
        assert(trace(pre).take(m as int) =~= trace(p).take(m as int));
    } else {
        assert(trace(z) =~= trace(p).take(m as int));
        assert forall|i:int| 0<=i<z.application.len() implies (#[trigger] z.application[i])==p.application[i] by {}
        if calls(p)<800 {
            assert(z.current =~= translated(p.vector,calls(p)).take(z.current.len() as int));
        }
        if m==trace(p).len() {
            assert(z.application =~= p.application);assert(z.current =~= p.current);
        }
    }
}
pub open spec fn accepted(reg:Registry,b:Capture,p:Prefix)->bool {
    let pc=auth::raw(reg,b);let n=calls(p);
    &&& rows(reg,b) && pc==stream(p.done)+p.application+p.current
    &&& pc.len()>0 ==> pc.first()==START
    &&& forall|i:int| 0<=i<pc.len() ==> {
        let x=#[trigger] pc[i];
        (x==START ==> i==0) && (x==RETURN ==> i+1==pc.len() && n==800)
    }
    &&& schedule(p)
}
// The cut keeps whole physical rows; producers split a run if the stop
// falls inside that run. No measured price, leaf ordinal or PC uniqueness is needed.
proof fn prefix_events(reg:Registry,r:Seq<Run>,t:Task,q:Seq<Seq<u64>>,k:int)
    requires q.len()==r.len(),0<=k<=r.len(),
    ensures ({
        let all=auth::events(reg,r,t,q);let head=auth::events(reg,r.take(k),t,q.take(k));
        head.len()<=all.len() && all.take(head.len() as int)==head
    }), decreases r.len()-k,
{
    if k<r.len() {
        prefix_events(reg,r.drop_last(),t,q.drop_last(),k);
        assert(r.take(k) =~= r.drop_last().take(k));assert(q.take(k) =~= q.drop_last().take(k));
        let head=auth::events(reg,r.take(k),t,q.take(k));
        assert(auth::events(reg,r,t,q).take(head.len() as int)
            =~= auth::events(reg,r.drop_last(),t,q.drop_last()).take(head.len() as int));
    } else {assert(r.take(k) =~= r);assert(q.take(k) =~= q);}
}
pub proof fn stopped(reg:Registry,b:Capture,p:Prefix,head:Capture,k:int)
    requires accepted(reg,b,p),0<=k<=b.runs.len(),head.runs==b.runs.take(k),
        head.client.is_some(),head.client.unwrap().thread==b.client.unwrap().thread,
        head.client.unwrap().pcs==b.client.unwrap().pcs.take(k),
    ensures accepted(reg,head,clip(p,auth::raw(reg,head).len())),
{
    let c=b.client.unwrap();let m=auth::raw(reg,head).len();let z=clip(p,m);
    prefix_events(reg,b.runs,c.thread,c.pcs,k);
    clipped(p,m);
    assert forall|i:int| 0<=i<head.runs.len() implies (#[trigger] head.runs[i])==b.runs[i]
        && head.client.unwrap().pcs[i]==c.pcs[i] by {}
    assert forall|i:int| 0<=i<m implies (#[trigger] auth::raw(reg,head)[i])==auth::raw(reg,b)[i] by {}
}
pub proof fn work(reg:Registry,b:Capture,p:Prefix)
    requires accepted(reg,b,p),
    ensures local(reg,b)==application_work(p)+libraries(p.vector,calls(p))+p.current.len(),
        p.current.len()<=fee(p.vector,calls(p)),
{
    assert forall|i:int| 0<=i<p.done.len() implies (#[trigger] p.done[i]).libc.len()==fee(p.vector,i as nat) by {
        extent(p.vector,i as nat);
    }
    if calls(p)<800 {extent(p.vector,calls(p));}
    sum_calls(p.done,p.vector);let t=b.client.unwrap();count_rows(reg,b.runs,t.thread,t.pcs);
}
pub proof fn correspondence(br:Registry,base:Capture,p:Prefix,dr:Registry,deployed:Capture,q:Prefix)
    requires measured_prefix(br,base,p),accepted(dr,deployed,q),p.vector==q.vector,
        calls(p)==calls(q),application_work(p)==application_work(q),
    ensures local(dr,deployed)-local(br,base)==q.current.len() as int-p.current.len() as int,
        q.current.len()==p.current.len() ==> local(dr,deployed)==local(br,base),
        q.current.len()==p.current.len() && q.current.len()>0 ==> {
            auth::raw(dr,deployed).last()==(auth::raw(br,base).last()+LEAF_SHIFT) as u64
        },
{
    super::work(br,base,p);work(dr,deployed,q);
    if q.current.len()==p.current.len() && q.current.len()>0 {
        let n=q.current.len()-1;
        assert(auth::raw(br,base).last()==p.current[n]);
        assert(p.current[n]==pcs(p.vector,calls(p))[n]);at_leaf(dr,deployed,q);
    }
}
pub proof fn paired(sr:Registry,sb:Capture,s:Prefix,vr:Registry,vb:Capture,v:Prefix)
    requires accepted(sr,sb,s),accepted(vr,vb,v),!s.vector,v.vector,
        calls(s)==calls(v),application_work(s)==application_work(v),
    ensures ({
        let diff=local(sr,sb)-local(vr,vb);
        &&& -77<=diff<=14782
        &&& calls(s)==800 ==> diff==14720
        &&& calls(s)==800 && application_work(s)==game::TOKENIZER_NONLIBC ==>
            local(sr,sb)==12_430_518_553 && local(vr,vb)==12_430_503_833
    }),
{
    let k=calls(s);work(sr,sb,s);work(vr,vb,v);completed(k);
    assert(band(800)==(14720int,-77int,14782int)) by(compute_only);
    if k<800 {interior(800,k,s.current.len(),v.current.len());}
    else {scalar::completed();avx::completed();
        assert((|i:nat|fee(false,i)) =~= (|i:nat|scalar::cost(i)));
        assert((|i:nat|fee(true,i)) =~= (|i:nat|avx::cost(i)));}
}
// Bind an observed nonempty in-leaf prefix to the actual last retired PC.
pub proof fn at_leaf(reg:Registry,b:Capture,p:Prefix)
    requires accepted(reg,b,p),p.current.len()>0,
    ensures ({
        let j=p.current.len()-1;let old=pcs(p.vector,calls(p))[j];let raw=auth::raw(reg,b);
        &&& j<pcs(p.vector,calls(p)).len() && raw.len()>0
        &&& raw.last()==(old+0x1000) as u64
    }),
{
    let j=p.current.len()-1;assert(p.current[j]==translated(p.vector,calls(p))[j]);
    assert(auth::raw(reg,b).last()==p.current[j]);
}
}
