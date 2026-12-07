//! Measured preparation prefixes at a common libc call ordinal across dispatch classes.
use super::*;
use crate::prepare_avx2_cost as avx;
use vstd::prelude::*;
#[path="deployed_tokenizer_prefix.rs"]
pub mod deployed;
#[path="prepare_avx2_pcs.rs"]
pub mod avx_leaf;
verus! {
pub open spec fn fee(vector:bool,i:nat)->nat {
    if vector {avx::cost(i)} else {scalar::cost(i)}
}
pub open spec fn pcs(v:bool,k:nat)->Seq<u64> {
    if v {avx_leaf::pcs(avx::cost(k))} else {leaf::pcs(scalar::cost(k))}
}
pub open spec fn known(v:bool,k:nat)->bool {
    if v {avx_leaf::known(avx::cost(k))} else {leaf::known(scalar::cost(k))}
}
pub proof fn extent(v:bool,k:nat)
    requires known(v,k),
    ensures pcs(v,k).len()==fee(v,k),
{if v {avx_leaf::extent(avx::cost(k));} else {leaf::extent(scalar::cost(k));}}
pub open spec fn app_only(v:bool,q:Seq<u64>)->bool {
    if !v {application(q)} else {forall|i:int| 0<=i<q.len() ==> !(0xdc3ad0<=#[trigger] q[i]<0xdc8900)}
}
pub struct Prefix {
    pub vector:bool,pub done:Seq<Segment>,pub application:Seq<u64>,pub current:Seq<u64>,
}
pub open spec fn calls(p:Prefix)->nat {p.done.len()}
pub open spec fn application_work(p:Prefix)->nat {app_count(p.done)+p.application.len()}
pub open spec fn libraries(vector:bool,n:nat)->nat {game::tokenizer_libc(|i:nat|fee(vector,i),n)}
pub open spec fn measured_prefix(reg:Registry,b:Capture,p:Prefix)->bool {
    let t=b.client.unwrap();let n=calls(p);let pc=auth::raw(reg,b);
    &&& b.client.is_some() && reg(t.thread) is Client && client_rows(reg,b.runs,t.thread,t.pcs)
    &&& pc==stream(p.done)+p.application+p.current
    &&& pc.len()>0 ==> pc.first()==ENTRY
    &&& n<=800 && application_work(p)<=game::TOKENIZER_NONLIBC
    &&& app_only(p.vector,p.application)
    &&& forall|i:int| 0<=i<n ==> app_only(p.vector,p.done[i].application) && known(p.vector,i as nat) &&
        (#[trigger] p.done[i]).libc==pcs(p.vector,i as nat)
    &&& if n==800 {p.current.len()==0} else {
        known(p.vector,n) && p.current.len()<=pcs(p.vector,n).len() &&
            p.current==pcs(p.vector,n).take(p.current.len() as int)
    }
}
pub proof fn scalar_return(reg:Registry,whole:Capture,head:Capture,b:Capture,c:Class,
    done:Seq<Segment>,trailer:Seq<u64>)
    requires consecutive(reg,whole,head,b,c),measured(reg,b,done,trailer),
    ensures measured_prefix(reg,b,Prefix{vector:false,done,application:trailer,current:seq![]}),
{
    assert((stream(done)+trailer+Seq::<u64>::empty()) =~= stream(done)+trailer);
}
proof fn sum_calls(p:Seq<Segment>,vector:bool)
    requires forall|i:int| 0<=i<p.len() ==> (#[trigger] p[i]).libc.len()==fee(vector,i as nat),
    ensures stream(p).len()==app_count(p)+libraries(vector,p.len()),
    decreases p.len(),
{
    if p.len()>0 {
        let pre=p.drop_last();
        assert forall|i:int| 0<=i<pre.len() implies (#[trigger] pre[i]).libc.len()==fee(vector,i as nat) by {
            assert(pre[i]==p[i]);
        }
        assert(p.last()==p[p.len()-1]);sum_calls(pre,vector);
    }
}
pub open spec fn local(reg:Registry,b:Capture)->int {
    amount(reg,b.runs,None) as int-auth::outside(reg,b.runs,b.client.unwrap().thread,None) as int
}
pub proof fn work(reg:Registry,b:Capture,p:Prefix)
    requires measured_prefix(reg,b,p),
    ensures local(reg,b)==application_work(p)+libraries(p.vector,calls(p))+p.current.len(),
        p.current.len()<=fee(p.vector,calls(p)),
{
    assert forall|i:int| 0<=i<p.done.len() implies (#[trigger] p.done[i]).libc.len()==fee(p.vector,i as nat) by {
        extent(p.vector,i as nat);
    }
    if calls(p)<800 {extent(p.vector,calls(p));}
    sum_calls(p.done,p.vector);
    auth::split(reg,b.runs,b.client.unwrap().thread,b.client.unwrap().pcs);
}
// Difference in completed library work, then the least and greatest differences
// over all earlier ordinals allowing each current call to stop independently.
pub open spec fn band(n:nat)->(int,int,int) decreases n {
    if n==0 {(0,0,0)} else {
        let i=(n-1) as nat;let b=band(i);let s=scalar::cost(i) as int;let v=avx::cost(i) as int;
        (b.0+s-v,if b.0-v<b.1 {b.0-v} else {b.1},if b.0+s>b.2 {b.0+s} else {b.2})
    }
}
proof fn completed(n:nat)
    ensures band(n).0==libraries(false,n) as int-libraries(true,n) as int,
    decreases n,
{if n>0 {completed((n-1) as nat);}}
proof fn interior(limit:nat,k:nat,s:nat,v:nat)
    requires k<limit,s<=scalar::cost(k),v<=avx::cost(k),
    ensures band(limit).1<=band(k).0+s as int-v as int<=band(limit).2,
    decreases limit-k,
{if k+1<limit {interior((limit-1) as nat,k,s,v);}}
pub proof fn paired(sr:Registry,sb:Capture,s:Prefix,vr:Registry,vb:Capture,v:Prefix)
    requires measured_prefix(sr,sb,s),measured_prefix(vr,vb,v),!s.vector,v.vector,
        calls(s)==calls(v),application_work(s)==application_work(v),
    ensures ({
        let d=local(sr,sb)-local(vr,vb);
        &&& -77<=d<=14782
        &&& calls(s)==800 ==> d==14720
        &&& calls(s)==800 && application_work(s)==game::TOKENIZER_NONLIBC ==>
            local(sr,sb)==12_430_518_553 && local(vr,vb)==12_430_503_833
    }),
{
    let k=calls(s);
    work(sr,sb,s);work(vr,vb,v);completed(k);
    assert(band(800)==(14720int,-77int,14782int)) by(compute_only);
    if k<800 {interior(800,k,s.current.len(),v.current.len());}
    else {
        scalar::completed();avx::completed();
        assert((|i:nat|fee(false,i)) =~= (|i:nat|scalar::cost(i)));
        assert((|i:nat|fee(true,i)) =~= (|i:nat|avx::cost(i)));
    }
}
}
