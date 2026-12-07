//! Two host lifecycle cuts enclosing a protocol exchange. Each sample covers
//! one entire task lifetime. Optional reads on the crossing tasks charge
//! their *interval differences*, without attributing their terminal totals
//! to the exchange or presuming that the guests expose hardware counters.
use super::{covered,domain,faithful,host_work,keys,measured,partition,task,Reading};
use crate::{retired_epoch::{Run,Task},two_guest_retirement as scope};
use vstd::prelude::*;

verus! {

pub enum Placement {Before,After,Inside,Crossing}
pub type Place=spec_fn(Task)->Placement;
pub type Deltas=spec_fn(Task)->Option<nat>;
pub struct Pieces {pub before:Seq<Run>,pub prefix:Seq<Run>,pub rest:Seq<Run>,pub after:Seq<Run>}
pub open spec fn whole(p:Pieces)->Seq<Run> {p.before+p.prefix+p.rest+p.after}
pub open spec fn absent(t:Task,r:Seq<Run>)->bool {
    forall|i:int| 0<=i<r.len() && #[trigger] r[i].user_mode ==> r[i].task!=t
}
pub open spec fn placed(t:Task,place:Place,delta:Deltas,p:Pieces)->bool {
    match place(t) {
        Placement::Before=>absent(t,p.prefix) && absent(t,p.rest) && absent(t,p.after),
        Placement::After=>absent(t,p.before) && absent(t,p.prefix) && absent(t,p.rest),
        Placement::Inside=>absent(t,p.before) && absent(t,p.after),
        Placement::Crossing=>delta(t).is_none() || delta(t)==Some(task(t,p.prefix)),
    }
}
pub struct Budget {pub resolved:nat,pub enclosed:nat,pub uncertain:nat}
pub open spec fn budget(s:Seq<Reading>,place:Place,delta:Deltas)->Budget decreases s.len() {
    if s.len()==0 {Budget{resolved:0,enclosed:0,uncertain:0}} else {
        let x=s.last();let b=budget(s.drop_last(),place,delta);
        match place(x.task) {
            Placement::Before|Placement::After=>b,
            Placement::Inside=>Budget{enclosed:b.enclosed+x.retired as nat,..b},
            Placement::Crossing=>match delta(x.task) {
                Some(n)=>Budget{resolved:b.resolved+n,..b},
                None=>Budget{uncertain:b.uncertain+x.retired as nat,..b},
            }
        }
    }
}
proof fn idle(t:Task,r:Seq<Run>)
    requires absent(t,r),
    ensures task(t,r)==0,
    decreases r.len(),
{
    if r.len()>0 {
        let a=r.drop_last();
        assert forall|i:int| 0<=i<a.len() implies #[trigger] a[i]==r[i] by {}
        idle(t,a);assert(r.last()==r[r.len()-1]);
    }
}
pub(super) proof fn joined(t:Task,a:Seq<Run>,b:Seq<Run>)
    ensures task(t,a+b)==task(t,a)+task(t,b),
    decreases b.len(),
{
    if b.len()==0 {assert(a+b =~= a);}
    else {joined(t,a,b.drop_last());assert((a+b).drop_last() =~= a+b.drop_last());}
}
pub open spec fn witnessed(s:Seq<Reading>,p:Pieces,place:Place,delta:Deltas)->bool {
    faithful(s,whole(p)) && forall|i:int| 0<=i<s.len() ==> placed((#[trigger] s[i]).task,place,delta,p)
}
pub proof fn exchange(s:Seq<Reading>,p:Pieces,place:Place,delta:Deltas)
    requires witnessed(s,p,place,delta),
    ensures ({
        let b=budget(s,place,delta);let h=host_work(keys(s),p.prefix);
        &&& b.resolved<=h<=b.resolved+b.enclosed+b.uncertain
        &&& p.rest.len()==0 ==> b.resolved+b.enclosed<=h
    }),
    decreases s.len(),
{
    if s.len()>0 {
        let a=s.drop_last();let x=s.last();let t=x.task;
        assert forall|i:int| 0<=i<a.len() implies #[trigger] a[i]==s[i] by {}
        assert(keys(a) =~= keys(s).drop_last());
        assert(keys(s).last()==t && s[s.len()-1]==x);
        exchange(a,p,place,delta);
        joined(t,p.before,p.prefix);
        joined(t,p.before+p.prefix,p.rest);
        joined(t,p.before+p.prefix+p.rest,p.after);
        assert(x.retired as nat==task(t,whole(p)));
        match place(t) {
            Placement::Before|Placement::After=>idle(t,p.prefix),
            Placement::Inside=>{idle(t,p.before);idle(t,p.after);},
            Placement::Crossing=>{},
        }
    }
}
// Preserve both independent guest terms in the real two-guest model.
pub proof fn physical(d:scope::Domains,h:scope::HostTree,s:Seq<Reading>,p:Pieces,place:Place,delta:Deltas)
    requires scope::separated(d),measured(s,d,h),covered(d,h,keys(s),p.prefix),witnessed(s,p,place,delta),
    ensures ({
        let b=budget(s,place,delta);
        let guests=domain(d.service,p.prefix)+domain(d.recipient,p.prefix);
        let n=scope::physical(d,h,p.prefix);
        &&& n.is_some() && guests+b.resolved<=n.unwrap()<=guests+b.resolved+b.enclosed+b.uncertain
        &&& p.rest.len()==0 ==> guests+b.resolved+b.enclosed<=n.unwrap()
    }),
{
    partition(d,h,s,p.prefix);exchange(s,p,place,delta);
}
}
