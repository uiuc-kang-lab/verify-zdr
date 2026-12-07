//! Release validated runnable instruction segments at public boundaries. A task
//! may receive new work after blocking, and private dispatch may choose its owner.
//! Compare retirement only at the end of a public quantum, including a quantum
//! selected adaptively from the public history.
use crate::{instruction_count_game as game, joint as j, receipt_time_profile as receipt,
    retirement_budget as b, retired_epoch as epoch};
#[path="raw_retirement.rs"]
pub mod raw;
use vstd::prelude::*;

verus! {

pub struct Slot {pub releases:Seq<nat>, pub quantum:nat}
pub struct Batch {pub owners:Seq<int>, pub runs:Seq<epoch::Run>}

pub open spec fn legal(cap:Seq<nat>,fees:Seq<nat>,owners:Seq<int>)->bool {
    fees.len()==owners.len() && forall|i:int| 0<=i<owners.len() ==> 0<=#[trigger] owners[i]<cap.len()
}

pub open spec fn deposit(cap:Seq<nat>,fees:Seq<nat>,owners:Seq<int>)->Seq<nat>
    decreases fees.len(),
{
    if fees.len()==0 || owners.len()==0 {cap} else {
        let i=owners.last();
        let prev=deposit(cap,fees.drop_last(),owners.drop_last());
        prev.update(i,prev[i]+fees.last())
    }
}

proof fn credit(cap:Seq<nat>,i:int,n:nat)
    requires 0<=i<cap.len(),
    ensures b::available(cap.update(i,cap[i]+n))==b::available(cap)+n,
    decreases cap.len(),
{
    let next=cap.update(i,cap[i]+n);
    if i+1==cap.len() {
        assert(next.drop_last() =~= cap.drop_last());
    } else {
        assert(next.drop_last() =~= cap.drop_last().update(i,cap[i]+n));
        credit(cap.drop_last(),i,n);
    }
}

proof fn deposits(roster:b::Roster,cap:Seq<nat>,fees:Seq<nat>,owners:Seq<int>)
    requires b::canonical(roster,cap),legal(cap,fees,owners),
    ensures b::canonical(roster,deposit(cap,fees,owners)),
        b::available(deposit(cap,fees,owners))==b::available(cap)+b::available(fees),
    decreases fees.len(),
{
    if fees.len()>0 {
        assert forall|i:int| 0<=i<owners.drop_last().len() implies
            0<=#[trigger] owners.drop_last()[i]<cap.len() by {assert(owners.drop_last()[i]==owners[i]);}
        deposits(roster,cap,fees.drop_last(),owners.drop_last());
        let prev=deposit(cap,fees.drop_last(),owners.drop_last());
        assert(owners.last()==owners[owners.len()-1]);
        credit(prev,owners.last(),fees.last());
    }
}

pub open spec fn forecast(opening:nat,slots:Seq<Slot>)->(nat,nat) decreases slots.len() {
    if slots.len()==0 {(0,opening)} else {
        let ready=opening+b::available(slots.first().releases);
        let take=b::allowance(slots.first().quantum,ready);
        let later=forecast((ready-take) as nat,slots.skip(1));
        (take+later.0,later.1)
    }
}

pub open spec fn flatten(batches:Seq<Batch>)->Seq<epoch::Run> decreases batches.len() {
    if batches.len()==0 {Seq::empty()} else {batches.first().runs+flatten(batches.skip(1))}
}

pub open spec fn after(reg:epoch::Registry,roster:b::Roster,cap:Seq<nat>,slots:Seq<Slot>,batches:Seq<Batch>)
    ->Seq<nat> decreases slots.len() {
    if slots.len()==0 || batches.len()==0 {cap} else {
        let ready=deposit(cap,slots.first().releases,batches.first().owners);
        after(reg,roster,b::remaining(reg,roster,ready,batches.first().runs),slots.skip(1),batches.skip(1))
    }
}

pub open spec fn checked(reg:epoch::Registry,roster:b::Roster,cap:Seq<nat>,slots:Seq<Slot>,batches:Seq<Batch>)
    ->bool decreases slots.len() {
    slots.len()==batches.len() && (slots.len()==0 || {
        let s=slots.first(); let x=batches.first();
        let ready=deposit(cap,s.releases,x.owners);
        &&& legal(cap,s.releases,x.owners)
        &&& b::checked(reg,roster,ready,s.quantum,x.runs)
        &&& checked(reg,roster,b::remaining(reg,roster,ready,x.runs),slots.skip(1),batches.skip(1))
    })
}

pub proof fn conservation(reg:epoch::Registry,roster:b::Roster,cap:Seq<nat>,slots:Seq<Slot>,batches:Seq<Batch>)
    requires b::canonical(roster,cap),checked(reg,roster,cap,slots,batches),
    ensures epoch::amount(reg,flatten(batches),None)==forecast(b::available(cap),slots).0,
        b::available(after(reg,roster,cap,slots,batches))==forecast(b::available(cap),slots).1,
        b::canonical(roster,after(reg,roster,cap,slots,batches)),
    decreases slots.len(),
{
    if slots.len()>0 {
        let s=slots.first(); let x=batches.first();
        let ready=deposit(cap,s.releases,x.owners);
        deposits(roster,cap,s.releases,x.owners);
        b::quantum(reg,roster,ready,s.quantum,x.runs);
        conservation(reg,roster,b::remaining(reg,roster,ready,x.runs),slots.skip(1),batches.skip(1));
        epoch::joined(reg,x.runs,flatten(batches.skip(1)),None);
    }
}

// Even work-conserving dispatch, identical public quanta and identical final
// totals do not suffice when a private wakeup can cross an earlier observation.
pub proof fn late_release()
    ensures ({
        let issue=Slot{releases:seq![1nat],quantum:1}; let idle=Slot{releases:seq![],quantum:1};
        &&& forecast(0,seq![issue])==(1nat,0nat)
        &&& forecast(0,seq![idle])==(0nat,0nat)
        &&& forecast(0,seq![issue,idle])==forecast(0,seq![idle,issue])
    }),
{
    reveal_with_fuel(forecast,3); reveal_with_fuel(b::available,2);
}

// Both calendars admit actual local scheduler traces in the same registry,
// with the same lifetime-qualified task and a single residual instruction.
pub proof fn release_witness()
    ensures exists|reg:epoch::Registry, roster:b::Roster, cap:Seq<nat>, a:Seq<Slot>, bslots:Seq<Slot>,
        left:Seq<Batch>, right:Seq<Batch>|
        b::canonical(roster,cap) && #[trigger] checked(reg,roster,cap,a,left)
        && #[trigger] checked(reg,roster,cap,bslots,right)
        && left.len()==2 && right.len()==2
        && epoch::amount(reg,left[0].runs,None)!=epoch::amount(reg,right[0].runs,None)
        && epoch::amount(reg,flatten(left),None)==epoch::amount(reg,flatten(right),None),
{
    let task=epoch::Task{domain:0,tid:0,birth:0};
    let reg:epoch::Registry=|_|epoch::Role::Service;
    let roster=b::decoder_roster(task);
    let cap=seq![0nat];
    let run=epoch::Run{task,helper_return:None,worker_invocation:None,user_mode:true,
                       component:epoch::Component::Residual,n:1};
    let issue=Slot{releases:seq![1nat],quantum:1}; let idle=Slot{releases:seq![],quantum:1};
    let active=Batch{owners:seq![0int],runs:seq![run]}; let empty=Batch{owners:seq![],runs:seq![]};
    let a=seq![issue,idle]; let bslots=seq![idle,issue];
    let left=seq![active,empty]; let right=seq![empty,active];
    assert(deposit(cap,issue.releases,active.owners) =~= seq![1nat]) by {reveal_with_fuel(deposit,2);}
    assert(b::remaining(reg,roster,seq![1nat],active.runs) =~= cap) by {
        reveal_with_fuel(b::remaining,2);
    }
    assert(b::checked(reg,roster,seq![1nat],1,active.runs)) by {reveal_with_fuel(b::checked,2);}
    assert(b::exhausted(cap)) by {reveal_with_fuel(b::exhausted,2);}
    reveal_with_fuel(checked,3);
    assert(checked(reg,roster,cap,a,left));
    assert(checked(reg,roster,cap,bslots,right));
    conservation(reg,roster,cap,a,left);
    conservation(reg,roster,cap,bslots,right);
    late_release();
    assert(epoch::amount(reg,left[0].runs,None)==1) by {reveal_with_fuel(epoch::amount,2);}
    assert(epoch::amount(reg,right[0].runs,None)==0);
    assert(b::available(cap)==0) by {reveal_with_fuel(b::available,2);}

}

pub type Calendar=spec_fn(game::Charge)->Seq<Slot>;
pub type Witness<M,R,A,T>=spec_fn(game::State<M,R>,game::Request,A,(bool,T),game::Charge)->Seq<Batch>;

// The scalar opening rolls forward from public releases and quotas. Only the
// local vector rolls forward from the actual dispatch. Individual balances
// and residual/component retirement need never be supplied as equalities.
pub open spec fn admitted<M,R,A,T>(z:game::Model<M,R,A,T>,reg:epoch::Registry,src:epoch::Source<M,R,A,T>,
    calendar:Calendar,wit:Witness<M,R,A,T>,roster:b::Roster,cap:Seq<nat>,opening:nat,s:game::State<M,R>,
    env:j::Env<game::Public,game::Request>,host:j::Host<game::Public,A>,h:j::History<game::Public>,t:Seq<(bool,T)>)
    ->bool decreases t.len() {
    if t.len()==0 || env(h).is_none() {true} else {
        let cmd=env(h).unwrap(); let a=host(j::host_history(h),cmd.1); let c=t[0];
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
        let v=src(s,cmd.0,a,c,p); let slots=calendar(p); let batches=wit(s,cmd.0,a,c,p);
        let f=forecast(opening,slots);
        let x=j::advance(game::native(epoch::model(z,reg,src)),host,s,h,cmd,c);
        &&& epoch::matches_windows(z.profile,reg,v) && flatten(batches)==v.runs
        &&& checked(reg,roster,cap,slots,batches)
        &&& game::public_cost(z.profile,p)==f.0
        &&& admitted(z,reg,src,calendar,wit,roster,after(reg,roster,cap,slots,batches),f.1,
                    x.0,env,host,h.push(x.1),t.skip(1))
    }
}

pub proof fn reached<M,R,A,T>(z:game::Model<M,R,A,T>,reg:epoch::Registry,src:epoch::Source<M,R,A,T>,
    calendar:Calendar,wit:Witness<M,R,A,T>,roster:b::Roster,cap:Seq<nat>,opening:nat,s:game::State<M,R>,
    env:j::Env<game::Public,game::Request>,host:j::Host<game::Public,A>,h:j::History<game::Public>,t:Seq<(bool,T)>)
    requires b::canonical(roster,cap),b::available(cap)==opening,
        admitted(z,reg,src,calendar,wit,roster,cap,opening,s,env,host,h,t),
    ensures epoch::reached(z,reg,src,s,env,host,h,t),
    decreases t.len(),
{
    if t.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap(); let a=host(j::host_history(h),cmd.1); let c=t[0];
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
        let slots=calendar(p); let batches=wit(s,cmd.0,a,c,p);
        conservation(reg,roster,cap,slots,batches);
        let x=j::advance(game::native(epoch::model(z,reg,src)),host,s,h,cmd,c);
        reached(z,reg,src,calendar,wit,roster,after(reg,roster,cap,slots,batches),forecast(opening,slots).1,
                x.0,env,host,h.push(x.1),t.skip(1));
    }
}

pub proof fn stopped<M,R,A,T>(z:game::Model<M,R,A,T>,reg:epoch::Registry,src:epoch::Source<M,R,A,T>,
    calendar:Calendar,wit:Witness<M,R,A,T>,roster:b::Roster,cap:Seq<nat>,opening:nat,s:game::State<M,R>,
    env:j::Env<game::Public,game::Request>,host:j::Host<game::Public,A>,h:j::History<game::Public>,t:Seq<(bool,T)>)
    requires receipt::valid(s.0),b::canonical(roster,cap),b::available(cap)==opening,
        admitted(z,reg,src,calendar,wit,roster,cap,opening,s,env,host,h,t),
    ensures j::run(game::native(epoch::model(z,reg,src)),env,host,s,h,t)==
        j::run(game::ideal(z),env,host,(receipt::corresponding(s.0),s.1),h,t),
{
    reached(z,reg,src,calendar,wit,roster,cap,opening,s,env,host,h,t);
    epoch::stopped(z,reg,src,s,env,host,h,t);
}
// Each public release can be a lower bound on a privately assigned batch of
// runnable work. A host may observe full quanta without learning the excess.
pub open spec fn quotas(slots:Seq<Slot>)->nat decreases slots.len() {
    if slots.len()==0 {0} else {slots.first().quantum+quotas(slots.skip(1))}
}
pub open spec fn covered(floor:nat,public:Seq<Slot>,actual:Seq<Slot>)->bool
    decreases public.len() {
    public.len()==actual.len() && (public.len()==0 || {
        let p=public.first();let a=actual.first();
        let promised=floor+b::available(p.releases);
        &&& p.quantum==a.quantum && p.quantum<=promised
        &&& b::available(p.releases)<=b::available(a.releases)
        &&& covered((promised-p.quantum) as nat,public.skip(1),actual.skip(1))
    })
}
pub proof fn lower_forecast(floor:nat,ready:nat,public:Seq<Slot>,actual:Seq<Slot>)
    requires floor<=ready,covered(floor,public,actual),
    ensures forecast(ready,actual).0==quotas(public),forecast(floor,public).0==quotas(public),
        forecast(floor,public).1<=forecast(ready,actual).1,
    decreases public.len(),
{
    if public.len()>0 {
        let p=public.first();let a=actual.first();
        lower_forecast((floor+b::available(p.releases)-p.quantum) as nat,
            (ready+b::available(a.releases)-a.quantum) as nat,public.skip(1),actual.skip(1));
    }
}
pub type PrivateCalendar<M,R,A,T>=spec_fn(game::State<M,R>,game::Request,A,(bool,T),game::Charge)->Seq<Slot>;
pub open spec fn covered_rounds<M,R,A,T>(z:game::Model<M,R,A,T>,reg:epoch::Registry,src:epoch::Source<M,R,A,T>,
    public:Calendar,actual:PrivateCalendar<M,R,A,T>,wit:Witness<M,R,A,T>,roster:b::Roster,cap:Seq<nat>,floor:nat,
    s:game::State<M,R>,env:j::Env<game::Public,game::Request>,host:j::Host<game::Public,A>,
    h:j::History<game::Public>,t:Seq<(bool,T)>)->bool decreases t.len() {
    if t.len()==0 || env(h).is_none() {true} else {
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);let c=t[0];
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
        let v=src(s,cmd.0,a,c,p);let slots=actual(s,cmd.0,a,c,p);let batches=wit(s,cmd.0,a,c,p);
        let x=j::advance(game::native(epoch::model(z,reg,src)),host,s,h,cmd,c);
        &&& epoch::matches_windows(z.profile,reg,v) && flatten(batches)==v.runs
        &&& checked(reg,roster,cap,slots,batches) && covered(floor,public(p),slots)
        &&& game::public_cost(z.profile,p)==quotas(public(p))
        &&& covered_rounds(z,reg,src,public,actual,wit,roster,after(reg,roster,cap,slots,batches),
                    forecast(floor,public(p)).1,x.0,env,host,h.push(x.1),t.skip(1))
    }
}
pub proof fn covered_reached<M,R,A,T>(z:game::Model<M,R,A,T>,reg:epoch::Registry,src:epoch::Source<M,R,A,T>,
    public:Calendar,actual:PrivateCalendar<M,R,A,T>,wit:Witness<M,R,A,T>,roster:b::Roster,cap:Seq<nat>,floor:nat,
    s:game::State<M,R>,env:j::Env<game::Public,game::Request>,host:j::Host<game::Public,A>,
    h:j::History<game::Public>,t:Seq<(bool,T)>)
    requires b::canonical(roster,cap),floor<=b::available(cap),
        covered_rounds(z,reg,src,public,actual,wit,roster,cap,floor,s,env,host,h,t),
    ensures epoch::reached(z,reg,src,s,env,host,h,t),
    decreases t.len(),
{
    if t.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);let c=t[0];
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
        let slots=actual(s,cmd.0,a,c,p);let batches=wit(s,cmd.0,a,c,p);
        conservation(reg,roster,cap,slots,batches);
        lower_forecast(floor,b::available(cap),public(p),slots);
        let x=j::advance(game::native(epoch::model(z,reg,src)),host,s,h,cmd,c);
        covered_reached(z,reg,src,public,actual,wit,roster,after(reg,roster,cap,slots,batches),
            forecast(floor,public(p)).1,x.0,env,host,h.push(x.1),t.skip(1));
    }
}
pub proof fn covered_stops<M,R,A,T>(z:game::Model<M,R,A,T>,reg:epoch::Registry,src:epoch::Source<M,R,A,T>,
    public:Calendar,actual:PrivateCalendar<M,R,A,T>,wit:Witness<M,R,A,T>,roster:b::Roster,cap:Seq<nat>,floor:nat,
    s:game::State<M,R>,env:j::Env<game::Public,game::Request>,host:j::Host<game::Public,A>,
    h:j::History<game::Public>,t:Seq<(bool,T)>)
    requires receipt::valid(s.0),b::canonical(roster,cap),floor<=b::available(cap),
        covered_rounds(z,reg,src,public,actual,wit,roster,cap,floor,s,env,host,h,t),
    ensures j::run(game::native(epoch::model(z,reg,src)),env,host,s,h,t)==
        j::run(game::ideal(z),env,host,(receipt::corresponding(s.0),s.1),h,t),
{
    covered_reached(z,reg,src,public,actual,wit,roster,cap,floor,s,env,host,h,t);
    epoch::stopped(z,reg,src,s,env,host,h,t);
}

// The shorter complete authenticated path supplies a conservative capacity.
// A quantum can include other admitted tasks, but this example has only the
// one ready interval. Extra work becoming runnable later needs its own release.
pub proof fn authenticated_quota(key_match:bool,done:nat,q:nat)
    requires done+q<=epoch::authenticated::length(false),
    ensures b::allowance(q,(epoch::authenticated::length(key_match)-done) as nat)==q,
        epoch::authenticated::length(false)==1831,epoch::authenticated::length(true)==1845,
        b::allowance(1832,epoch::authenticated::length(false))==1831,
        b::allowance(1832,epoch::authenticated::length(true))==1832,
{}

}
