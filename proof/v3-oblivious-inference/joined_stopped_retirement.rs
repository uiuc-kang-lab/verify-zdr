//! Physical retirement at any reached observation of a joined invocation.
use super::{joined,domain,host_work,keys,partition,sweeps};
use super::service_floor::residual::grants;
use joined::credit::{self,cut::{Event,Phase,State}};
use crate::{retired_epoch::{Invocation,Run},two_guest_retirement as scope};
use vstd::prelude::*;

verus! {
pub struct Observation {
    pub capture:sweeps::Capture,pub invocation:Invocation,pub slots:Seq<Option<Run>>,
    pub events:Seq<Event>,pub states:Seq<State>,pub points:Seq<credit::Point>,
}
pub open spec fn projected(o:Observation)->bool {
    let c=o.capture;
    &&& 0<=c.begin<=c.end<=c.runs.len() && joined::common_rows(c,o.invocation,o.slots,o.events)
    &&& joined::rows(o.slots,o.events.len())==c.runs.subrange(c.begin,c.end)
    &&& credit::observed(o.states,o.events,o.points)
    &&& o.states[0].phase==Phase::Before && o.states[0].model==0 && o.points[0]==credit::begin()
}
pub open spec fn faithful(o:Observation)->bool {projected(o) && sweeps::valid(o.capture)}
pub open spec fn generator(o:Observation)->nat {credit::ordinal(o.points.last())}
pub open spec fn other_guests(o:Observation)->nat {
    let c=o.capture;let r=c.runs.subrange(c.begin,c.end);
    joined::remaining(c.d.service,o.invocation,r)+domain(c.d.recipient,r)
}
// A native service prefix needs ordered retirement rows. Pricing its
// generator portion does not use a cumulative host counter read at this cut.
pub proof fn service(o:Observation)
    requires projected(o),
    ensures ({
        let c=o.capture;let r=c.runs.subrange(c.begin,c.end);
        &&& o.states.last().model==generator(o)<=2_015_148_178_841
        &&& domain(c.d.service,r)==generator(o)+joined::remaining(c.d.service,o.invocation,r)
        &&& o.states.last().all==o.states[0].all+scope::physical(c.d,c.h,r).unwrap()
    }),
{
    joined::prefix(o.capture,o.invocation,o.slots,o.events,o.states,o.events.len());
    credit::bounded(o.states,o.events,o.points,o.events.len());
}
// Each witness can end immediately at the opening, in the middle of a reset
// or decoder call, or on a failed path. No later event or receipt is required.
pub proof fn at_stop(o:Observation)
    requires faithful(o),
    ensures ({
        let c=o.capture;let r=c.runs.subrange(c.begin,c.end);let h=sweeps::host_bounds(c);
        let guest=generator(o)+other_guests(o);
        &&& o.states.last().model==generator(o)<=2_015_148_178_841
        &&& sweeps::total(c)==Some(guest+host_work(keys(c.terminal),r))
        &&& o.states.last().all==o.states[0].all+sweeps::total(c).unwrap()
        &&& guest+h.low<=sweeps::total(c).unwrap()<=guest+h.high
    }),
{
    let c=o.capture;service(o);
    partition(c.d,c.h,c.terminal,c.runs.subrange(c.begin,c.end));
    sweeps::physical(c.d,c.h,c.terminal,c.runs,c.begin,c.end,c.open,c.close);
}

// The two runs may stop at different native PCs and have different task
// lifetimes. Debit each arm's actual progress, including partial callees.
pub proof fn difference(a:Observation,b:Observation)
    requires faithful(a),faithful(b),
    ensures ({
        let ha=sweeps::host_bounds(a.capture);let hb=sweeps::host_bounds(b.capture);
        let dg=generator(b) as int-generator(a) as int;
        let dr=other_guests(b) as int-other_guests(a) as int;
        let dt=sweeps::total(b.capture).unwrap() as int-sweeps::total(a.capture).unwrap() as int;
        &&& dg+dr+hb.low as int-ha.high as int<=dt<=dg+dr+hb.high as int-ha.low as int
        &&& dt==0 ==> ha.low as int-hb.high as int-dg<=dr<=ha.high as int-hb.low as int-dg
    }),
{at_stop(a);at_stop(b);}
// The same worker can run setup code before the first cut. Only the suffix
// under this grant is constrained to the active generation invocation.
proof fn suffix(v:grants::Provider,r:Seq<Run>,w:Seq<Run>)
    requires grants::closed(v,w),
    ensures domain(v.d.service,r+w)+joined::remaining(v.d.service,v.inv,r)
        ==domain(v.d.service,r)+joined::remaining(v.d.service,v.inv,r+w)+super::task(v.inv.task,w),
        scope::physical(v.d,v.h,r).is_some() ==> scope::physical(v.d,v.h,r+w)==
            Some(scope::physical(v.d,v.h,r).unwrap()+grants::other(v,w)+super::task(v.inv.task,w)),
    decreases w.len(),
{
    if w.len()==0 {assert(r+w =~= r);}
    else {
        let pre=w.drop_last();let x=w.last();
        assert forall|i:int| 0<=i<pre.len() implies (#[trigger] pre[i])==w[i] by {}
        suffix(v,r,pre);
        assert(x==w[w.len()-1]);
        assert((r+w).drop_last() =~= r+pre);
        assert((r+w).last()==x);
    }
}
pub open spec fn extends(a:Observation,b:Observation)->bool {
    let x=a.capture;let y=b.capture;
    &&& a.invocation==b.invocation && x.d==y.d && x.h==y.h && x.runs==y.runs
    &&& x.begin==y.begin && x.end<=y.end
}
pub open spec fn provider(o:Observation)->grants::Provider {
    grants::Provider{d:o.capture.d,h:o.capture.h,inv:o.invocation}
}
pub open spec fn window(a:Observation,b:Observation)->Seq<Run> {
    b.capture.runs.subrange(a.capture.end,b.capture.end)
}
pub open spec fn funded(a:Observation,b:Observation,q:nat)->bool {
    &&& extends(a,b) && grants::closed(provider(a),window(a,b))
    &&& grants::funded(provider(a),window(a,b),generator(a),q)
}
// A funded quantum fixes the ending instruction ordinal even if its final
// native PC, the number of interleavings and the public task IDs differ.
pub proof fn grant(a:Observation,b:Observation,q:nat)
    requires projected(a),projected(b),funded(a,b,q),
    ensures generator(b)==generator(a)+grants::debit(generator(a),q),
        sweeps::total(b.capture)==Some(sweeps::total(a.capture).unwrap()
            +grants::other(provider(a),window(a,b))+grants::debit(generator(a),q)),
{
    service(a);service(b);
    let x=a.capture;let y=b.capture;let v=provider(a);let w=window(a,b);
    let r=x.runs.subrange(x.begin,x.end);
    let all=y.runs.subrange(y.begin,y.end);
    assert(all =~= r+w);
    joined::prefix(x,a.invocation,a.slots,a.events,a.states,a.events.len());
    joined::prefix(y,b.invocation,b.slots,b.events,b.states,b.events.len());
    suffix(v,r,w);
    grants::cut(v,w,generator(a),q);
    grants::split(v,w);
}

pub type History=Seq<nat>;
// The observer can stop or issue another quantum using its entire count
// history. The witnesses cover only observations actually reached in this arm.
pub open spec fn follows(o:Observation,next:Seq<Observation>,h:History,
    policy:grants::Grants,rest:grants::Residual,fuel:nat)->bool decreases fuel
{
    if fuel==0 || generator(o)==grants::FULL || policy(h).is_none() {next.len()==0}
    else if next.len()==0 {false} else {
        let n=next.first();
        &&& faithful(n) && funded(o,n,policy(h).unwrap())
        &&& grants::other(provider(o),window(o,n))==rest(h)
        &&& follows(n,next.skip(1),h.push(sweeps::total(n.capture).unwrap()),policy,rest,(fuel-1) as nat)
    }
}
pub open spec fn counts(next:Seq<Observation>)->History {
    next.map(|_:int,n:Observation|sweeps::total(n.capture).unwrap())
}
pub proof fn adaptive(a:Observation,x:Seq<Observation>,b:Observation,y:Seq<Observation>,
    h:History,policy:grants::Grants,rest:grants::Residual,fuel:nat)
    requires faithful(a),faithful(b),generator(a)==generator(b),sweeps::total(a.capture)==sweeps::total(b.capture),
        follows(a,x,h,policy,rest,fuel),follows(b,y,h,policy,rest,fuel),
    ensures counts(x)==counts(y),
    decreases fuel,
{
    if fuel>0 && generator(a)!=grants::FULL && policy(h).is_some() {
        let n=x.first();let m=y.first();let q=policy(h).unwrap();
        grant(a,n,q);grant(b,m,q);
        adaptive(n,x.skip(1),m,y.skip(1),h.push(sweeps::total(n.capture).unwrap()),policy,rest,(fuel-1) as nat);
        assert(counts(x) =~= seq![sweeps::total(n.capture).unwrap()]+counts(x.skip(1)));
        assert(counts(y) =~= seq![sweeps::total(m.capture).unwrap()]+counts(y.skip(1)));
    } else {assert(counts(x) =~= counts(y));}
}

}
