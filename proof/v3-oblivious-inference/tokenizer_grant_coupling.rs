//! Local scheduler checks debit a single tokenizer invocation; other tasks may interleave.
use super::*;
use crate::{retirement_budget as budget,retired_epoch::{self as epoch,Role}};
use vstd::prelude::*;
#[path="tokenizer_grant_pcs.rs"]
pub mod native;
verus! {
pub open spec fn only(t:Task)->Registry {
    |q:Task| if q==t {Role::Client} else {Role::External}
}
pub open spec fn length(v:bool)->nat {if v {12_430_503_833} else {12_430_518_553}}
pub open spec fn complete(reg:Registry,b:Capture,p:Prefix)->bool {
    accepted(reg,b,p) && auth::raw(reg,b).len()>0 && auth::raw(reg,b).last()==RETURN
        && application_work(p)==game::TOKENIZER_NONLIBC
}
pub proof fn capacity(reg:Registry,b:Capture,p:Prefix)
    requires complete(reg,b,p),
    ensures auth::raw(reg,b).len()==length(p.vector),
{
    let raw=auth::raw(reg,b);assert(raw[raw.len()-1]==RETURN);work(reg,b,p);
    let t=b.client.unwrap();count_rows(reg,b.runs,t.thread,t.pcs);
    scalar::completed();avx::completed();
    if p.vector {assert((|i:nat|fee(true,i)) =~= (|i:nat|avx::cost(i)));}
    else {assert((|i:nat|fee(false,i)) =~= (|i:nat|scalar::cost(i)));}
}
// This evidence contains no expected task count. Each included run must fit
// both the remaining native capacity and the remaining instruction grant.
pub open spec fn funded(b:Capture,cap:nat,q:nat)->bool {
    let t=b.client.unwrap().thread;
    budget::checked(only(t),budget::decoder_roster(t),seq![cap],q,b.runs)
}
pub proof fn charge(reg:Registry,b:Capture,cap:nat,q:nat)
    requires rows(reg,b),funded(b,cap,q),
    ensures auth::raw(reg,b).len()==budget::allowance(q,cap),
        amount(reg,b.runs,None)==auth::outside(reg,b.runs,b.client.unwrap().thread,None)+budget::allowance(q,cap),
{
    let t=b.client.unwrap();let roster=budget::decoder_roster(t.thread);
    let caps=seq![cap];assert(budget::canonical(roster,caps));
    budget::quantum(only(t.thread),roster,caps,q,b.runs);
    reveal_with_fuel(budget::available,2);
    isolated(reg,b.runs,t.thread,t.pcs);count_rows(reg,b.runs,t.thread,t.pcs);
}
proof fn isolated(reg:Registry,r:Seq<Run>,t:Task,pcs:Seq<Seq<u64>>)
    requires reg(t) is Client,r.len()==pcs.len(),forall|i:int| 0<=i<r.len() &&
        included(reg,#[trigger] r[i]) && r[i].task==t ==> pcs[i].len()==r[i].n,
    ensures amount(only(t),r,None)==auth::events(reg,r,t,pcs).len(),
    decreases r.len(),
{
    if r.len()>0 {
        let a=r.drop_last();let b=pcs.drop_last();
        assert forall|i:int| 0<=i<a.len() implies #[trigger] a[i]==r[i] && b[i]==pcs[i] by {}
        assert(r.last()==r[r.len()-1]);assert(pcs.last()==pcs[pcs.len()-1]);isolated(reg,a,t,b);
    }
}
pub open spec fn physical_prefix(b:Capture,h:Capture,k:int)->bool {
    &&& 0<=k<=b.runs.len() && h.runs==b.runs.take(k)
    &&& h.client.is_some() && h.client.unwrap().thread==b.client.unwrap().thread
    &&& h.client.unwrap().pcs==b.client.unwrap().pcs.take(k)
}
// The cuts can be at different physical row numbers. Equal instruction grants
// imply equal *local counts* without any assumption about matching stage cursors.
pub proof fn whole(reg:Registry,b:Capture,p:Prefix,h:Capture,k:int,q:nat)
    requires complete(reg,b,p),physical_prefix(b,h,k),funded(h,length(p.vector),q),
    ensures ({
        let n=budget::allowance(q,length(p.vector));let x=clip(p,n);
        &&& accepted(reg,h,x) && auth::raw(reg,h).len()==n
        &&& local(reg,h)==n && local(reg,h)==application_work(x)+libraries(x.vector,calls(x))+x.current.len()
    }),
{
    capacity(reg,b,p);stopped(reg,b,p,h,k);charge(reg,h,length(p.vector),q);
    work(reg,h,clip(p,auth::raw(reg,h).len()));
}
// Actual ordinal-to-PC correspondence is available through the normalization
// entry, including length normalization, refusal masking and the first libc calls.
pub open spec fn native_rows(reg:Registry,b:Capture,v:bool,start:nat)->bool {
    let raw=auth::raw(reg,b);
    &&& rows(reg,b) && start+raw.len()<=native::length(v)
    &&& forall|i:int| 0<=i<raw.len() ==> (#[trigger] raw[i])==native::pc(v,(start+i) as nat)
}
pub proof fn frontier(ar:Registry,a:Capture,br:Registry,b:Capture,v:bool,start:nat,q:nat)
    requires native_rows(ar,a,v,start),native_rows(br,b,v,start),
        funded(a,(native::length(v)-start) as nat,q),funded(b,(native::length(v)-start) as nat,q),
    ensures ({
        let left=auth::raw(ar,a);let right=auth::raw(br,b);
        let n=budget::allowance(q,(native::length(v)-start) as nat);
        &&& left==right && left.len()==n && right.len()==n
        &&& local(ar,a)==local(br,b)
        &&& native::pc(v,start+left.len())==native::pc(v,start+right.len())
        &&& amount(ar,a.runs,None) as int-amount(br,b.runs,None) as int==
            auth::outside(ar,a.runs,a.client.unwrap().thread,None) as int-auth::outside(br,b.runs,b.client.unwrap().thread,None) as int
    }),
{
    let cap=(native::length(v)-start) as nat;charge(ar,a,cap,q);charge(br,b,cap,q);
    assert(auth::raw(ar,a) =~= auth::raw(br,b));
}
// Successive task grants may depend on all already observed aggregate counts.
// Cumulative totals include other-task retirements; the client grant applies
// only to the selected task. Outside-work agreement remains an explicit cost.
pub type History=Seq<nat>;
pub type Policy=spec_fn(History)->Option<nat>;
pub type Other=spec_fn(History)->nat;
pub open spec fn next(h:History,cost:nat)->History {
    h.push(if h.len()==0 {cost} else {h.last()+cost})
}
pub open spec fn actual(reg:Registry,h:History,rows:Seq<Capture>)->History decreases rows.len() {
    if rows.len()==0 {h} else {actual(reg,next(h,amount(reg,rows.first().runs,None)),rows.skip(1))}
}
pub open spec fn legal(reg:Registry,t:Task,remaining:nat,host:Policy,other:Other,
    h:History,cuts:Seq<Capture>,fuel:nat)->bool decreases fuel {
    if fuel==0 || host(h).is_none() || remaining==0 {cuts.len()==0} else if cuts.len()==0 {false}
    else {
        let c=cuts.first();let spent=auth::raw(reg,c).len();
        &&& rows(reg,c) && c.client.unwrap().thread==t && funded(c,remaining,host(h).unwrap())
        &&& auth::outside(reg,c.runs,t,None)==other(h)
        &&& legal(reg,t,(remaining-spent) as nat,host,other,next(h,amount(reg,c.runs,None)),
            cuts.skip(1),(fuel-1) as nat)
    }
}
pub proof fn adaptive(ar:Registry,at:Task,a:Seq<Capture>,br:Registry,bt:Task,b:Seq<Capture>,
    remaining:nat,host:Policy,other:Other,h:History,fuel:nat)
    requires legal(ar,at,remaining,host,other,h,a,fuel),legal(br,bt,remaining,host,other,h,b,fuel),
    ensures actual(ar,h,a)==actual(br,h,b),
    decreases fuel,
{
    if fuel>0 && host(h).is_some() && remaining>0 {
        let q=host(h).unwrap();let x=a.first();let y=b.first();
        charge(ar,x,remaining,q);charge(br,y,remaining,q);
        adaptive(ar,at,a.skip(1),br,bt,b.skip(1),(remaining-auth::raw(ar,x).len()) as nat,
            host,other,next(h,amount(ar,x.runs,None)),(fuel-1) as nat);
    }
}

}
