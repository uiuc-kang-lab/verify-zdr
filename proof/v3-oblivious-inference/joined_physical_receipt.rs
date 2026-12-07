//! One joined invocation and its disjoint physical service, recipient, and host work.
#[path="joined_generation_credit.rs"] pub mod credit;
use credit::cut::{Event,Phase,State,step};
use super::{keys,domain,host_work,partition,sweeps};
use crate::{retired_epoch::{Component,Invocation,Run},two_guest_retirement as scope};
use crate::receipt_time_profile::signed;
use vstd::prelude::*;

verus! {
pub open spec fn selected(inv:Invocation,x:Run)->bool {
    x.user_mode && x.task==inv.task && x.worker_invocation==Some(inv.number)
        && matches!(x.component,Component::Generate|Component::Step|Component::Reset)
}
pub open spec fn remaining(service:nat,inv:Invocation,r:Seq<Run>)->nat decreases r.len() {
    if r.len()==0 {0} else {
        let x=r.last();
        remaining(service,inv,r.drop_last())+
            if x.user_mode && x.task.domain==service && !selected(inv,x) {x.n} else {0}
    }
}
// A slot consumes at most one actual run. Queue, control and zero-work events
// may consume no row. Other work can interrupt the generator at any split.
pub open spec fn rows(a:Seq<Option<Run>>,j:nat)->Seq<Run> decreases j {
    if j==0 {Seq::empty()} else {
        let prev=rows(a,(j-1) as nat);
        match a[j as int-1] { Some(x)=>prev.push(x),None=>prev }
    }
}
pub open spec fn binds(c:sweeps::Capture,inv:Invocation,v:Option<Run>,e:Event)->bool {
    match v {
        None=>match e {Event::GenerateRun(_)=>false,Event::Other(n)=>n==0,_=>true},
        Some(x)=> {
            let member=scope::member(c.d,c.h,x.task);
            (!x.user_mode || member.is_some()) && match e {
                Event::GenerateRun(n)=>selected(inv,x) && n==x.n,
                Event::Other(n)=>!selected(inv,x) && n==if x.user_mode && member==Some(true) {x.n} else {0},
                _=>false,
            }
        }
    }
}
pub open spec fn common_rows(c:sweeps::Capture,inv:Invocation,a:Seq<Option<Run>>,e:Seq<Event>)->bool {
    &&& inv.task.domain==c.d.service && a.len()==e.len() && e.len()>0 && e[0]==Event::Open
    &&& forall|i:int| 0<=i<e.len() ==> #[trigger] binds(c,inv,a[i],e[i])
}
pub open spec fn common(c:sweeps::Capture,inv:Invocation,a:Seq<Option<Run>>,e:Seq<Event>)->bool {
    &&& common_rows(c,inv,a,e)
    &&& rows(a,a.len())==c.runs.subrange(c.begin,c.end)
    &&& e.len()>=2 && e.last()==Event::Sign
}
pub proof fn prefix(c:sweeps::Capture,inv:Invocation,a:Seq<Option<Run>>,e:Seq<Event>,s:Seq<State>,j:nat)
    requires common_rows(c,inv,a,e),s.len()==e.len()+1,s[0].phase==Phase::Before,s[0].model==0,j<=e.len(),
        forall|i:int| 0<=i<e.len() ==> #[trigger] step(s[i],e[i],s[i+1]),
    ensures ({
        let r=rows(a,j);
        &&& scope::physical(c.d,c.h,r).is_some()
        &&& s[j as int].all==s[0].all+scope::physical(c.d,c.h,r).unwrap()
        &&& domain(c.d.service,r)==s[j as int].model+remaining(c.d.service,inv,r)
        &&& j>0 ==> s[j as int].phase!=Phase::Before && s[j as int].open==s[0].all
    }),
    decreases j,
{
    if j>0 {
        let i=j as int-1;
        prefix(c,inv,a,e,s,i as nat);
        let r=rows(a,i as nat);
        let n=scope::physical(c.d,c.h,r).unwrap();
        assert(binds(c,inv,a[i],e[i]));
        assert(step(s[i],e[i],s[i+1]));
        match a[i] {
            Some(x)=>{
                assert(r.push(x).drop_last() =~= r);
                let m=scope::member(c.d,c.h,x.task);
                match e[i] {
                    Event::GenerateRun(k)=>{assert(m==Some(true));},
                    Event::Other(k)=>{},
                    _=>{},
                }
            },
            None=>{match e[i] {Event::Other(_)|Event::Open|Event::Sign=>{},_=>{match s[i].phase {_=>{}}}}}
        }
    }
}
pub proof fn physical_receipt(c:sweeps::Capture,inv:Invocation,a:Seq<Option<Run>>,e:Seq<Event>,
    s:Seq<State>,p:Seq<credit::Point>,q:Seq<credit::Queue>,flags:Seq<u32>)
    requires sweeps::valid(c),common(c,inv,a,e),credit::observed(s,e,p),credit::queues(e,q,flags),
        s[0].phase==Phase::Before,s[0].model==0,p[0]==credit::begin(),s.last().phase==Phase::Signed,
    ensures ({
        let r=c.runs.subrange(c.begin,c.end);
        let fixed=2_015_148_178_841nat;
        let rest=remaining(c.d.service,inv,r);
        let recipient=domain(c.d.recipient,r);
        let host=host_work(keys(c.terminal),r);
        let bounds=sweeps::host_bounds(c);
        &&& s.last().model==fixed && domain(c.d.service,r)==fixed+rest
        &&& sweeps::total(c)==Some(fixed+rest+recipient+host)
        &&& s.last().sign==s.last().open+sweeps::total(c).unwrap()
        &&& fixed+rest+recipient+bounds.low<=sweeps::total(c).unwrap()
                <=fixed+rest+recipient+bounds.high
    }),
{
    credit::ordinary_signed(s,e,p,q,flags);
    prefix(c,inv,a,e,s,e.len());
    let i=e.len() as int-1;
    assert(step(s[i],e[i],s[i+1]));
    partition(c.d,c.h,c.terminal,c.runs.subrange(c.begin,c.end));
    sweeps::physical(c.d,c.h,c.terminal,c.runs,c.begin,c.end,c.open,c.close);
}

// Form a conservative closing sweep from the earlier request milestone and
// the later response milestone. The issuing event carries no PMU read.
pub open spec fn bracket(a:sweeps::Samples,b:sweeps::Samples)->sweeps::Samples {
    |t| sweeps::Sweep{early:a(t).early,late:b(t).late}
}
pub proof fn wire_capture(c:sweeps::Capture,action:signed::Events,index:spec_fn(nat)->nat,
    lo:int,hi:int,before:sweeps::Samples,after:sweeps::Samples)
    requires signed::accepted(action),signed::nondecreasing(index),c.end==index(action.issued),
        0<=c.begin<=lo<=index(action.request_released),
        index(action.response_arrived)<=hi<=c.runs.len(),
        scope::separated(c.d),super::measured(c.terminal,c.d,c.h),
        super::covered(c.d,c.h,keys(c.terminal),c.runs.subrange(c.begin,c.end)),
        sweeps::faithful(keys(c.terminal),c.runs,c.begin,lo,c.open,before),
        sweeps::faithful(keys(c.terminal),c.runs,c.begin,hi,c.open,after),
        c.close==bracket(before,after),
    ensures sweeps::valid(c),
{
    signed::at_cut(action,action.issued);
    assert(index(action.request_released)<=index(action.issued)<=index(action.response_arrived));
    let ts=keys(c.terminal);
    assert forall|k:int| 0<=k<ts.len() implies {
        let t=#[trigger] ts[k];
        sweeps::surrounds(t,(c.open)(t),c.runs,c.begin) &&
        sweeps::surrounds(t,(c.close)(t),c.runs,c.end)
    } by {
        let t=ts[k];
        assert(sweeps::surrounds(t,before(t),c.runs,lo));
        assert(sweeps::surrounds(t,after(t),c.runs,hi));
    }
}
}
