//! Release the staged record using only a public EOF and a monotonic clock.
use crate::adaptive_dispatch as a;
use crate::recipient_probes as p;
use crate::release_slots as slots;
use crate::wake_simulator as sim;
use vstd::prelude::*;

verus! {
pub open spec fn due(now:nat,base:nat)->nat {
    if now<base {0} else if now>=base+1023*250000 {1024}
    else {1+((now-base) as nat)/250000}
}
pub open spec fn progress(eof:nat,now:nat)->nat {
    let writes=due(now,eof+1000125000);let closes=due(now,eof+1400125000);
    if closes>0 {1026+closes} else if writes>0 {1+writes} else {0}
}
fn due_elapsed(t:u64,base:u64)->(n:u32)
    requires base<=2000000000,
    ensures n as nat==due(t as nat,base as nat),
{
    if t<base {0} else if t>=base+255750000 {1024}
    else {1+((t-base)/250000) as u32}
}
pub fn clock_progress(eof:u64,now:u64)->(g:u32)
    ensures g as nat==progress(eof as nat,now as nat),
{
    let t=if now>=eof {now-eof} else {0};
    let writes=due_elapsed(t,1000125000);let closes=due_elapsed(t,1400125000);
    if closes>0 {1026+closes} else if writes>0 {1+writes} else {0}
}
pub fn gates(word:u32,eof:u64,now:u64)->(result:(bool,bool))
    requires word<16777216,
    ensures result==sim::release(slots::slots(word as nat).0,slots::slots(word as nat).1,
        progress(eof as nat,now as nat)),
{
    sim::gates(word,clock_progress(eof,now))
}
pub proof fn meaning(eof:nat,now:nat,w:nat,c:nat)
    requires w<1024,c<1024,
    ensures sim::release(w,c,progress(eof,now))==
        (now>=slots::at(eof+1000125000,w),now>=slots::at(eof+1400125000,c)),
{}
pub proof fn monotone(eof:nat,x:nat,y:nat)
    requires x<=y,
    ensures progress(eof,x)<=progress(eof,y),
{}
pub open spec fn driver<S>(eof:nat,clock:a::Driver<S>)->a::Driver<S> {
    a::Driver{next:|s:S| match (clock.next)(s) {
        None=>None,Some((now,cmd))=>Some((progress(eof,now),cmd))
    },receive:clock.receive}
}
pub proof fn ordered<S>(eof:nat,clock:a::Driver<S>)
    requires sim::ordered(clock),
    ensures sim::ordered(driver(eof,clock)),
{
    let mapped=driver(eof,clock);
    assert forall|s:S,r:p::Reply| #![trigger (mapped.receive)(s,r)] match
        ((mapped.next)(s),(mapped.next)((mapped.receive)(s,r))) {
            (Some((x,_)),Some((y,_)))=>x<=y,_=>true
        } by {
        if let Some((x,_))=(clock.next)(s) {
            if let Some((y,_))=(clock.next)((clock.receive)(s,r)) {monotone(eof,x,y);}
        }
    }
}
pub open spec fn dispatch(eof:nat,w:nat,c:nat)->(nat,nat) {
    (slots::at(eof+1000125000,w),slots::at(eof+1400125000,c))
}
// Eliminate the synthetic progress coordinate: the very same state is
// reached by an ordinary nanosecond driver with these two release times.
pub proof fn physical<S>(clock:a::Driver<S>,t:sim::Private<S>,d:Seq<u8>,eof:nat,last:nat,n:nat)
    requires sim::ordered(clock),t.w<1024,t.c<1024,
        (clock.next)(t.state).is_some() ==> (clock.next)(t.state).unwrap().0>=last,
    ensures ({
        let (w,c)=dispatch(eof,t.w,t.c);
        crate::wake_order::finish(sim::source(driver(eof,clock),d),t,n).state==
            a::drive(clock,t.state,d,t.used,last,w,c,n)
    }), decreases n,
{
    if n>0 {
        if let Some((now,cmd))=(clock.next)(t.state) {
            meaning(eof,now,t.w,t.c);
            let mapped=driver(eof,clock);let src=sim::source(mapped,d);
            let (w,c)=dispatch(eof,t.w,t.c);
            let r=p::result(d,t.used,p::phase(w,c,now),cmd);
            assert(r==sim::protected_reply(mapped,t,d));
            assert(match ((clock.next)(t.state),(clock.next)((clock.receive)(t.state,r))) {
                (Some((x,_)),Some((y,_)))=>x<=y,_=>true
            });
            physical(clock,(src.advance)(t),d,eof,now,(n-1) as nat);
        }
    }
}
}

verus! {
// A bracket is safe for every slot when even the latest slot that could
// start by its upper endpoint has completed by its lower endpoint.
pub open spec fn clear(base:nat,lo:nat,hi:nat,late:nat)->bool {
    let n=due(hi,base);
    n==0 || slots::at(base,(n-1) as nat)+late<=lo
}
pub proof fn clear_exact(base:nat,lo:nat,hi:nat,late:nat)
    requires lo<=hi,
    ensures clear(base,lo,hi,late)==(forall|i:nat| i<1024 ==>
        !(#[trigger] slots::at(base,i)<=hi && lo<slots::at(base,i)+late)),
{
    let n=due(hi,base);
    assert forall|i:nat| i<1024 implies (#[trigger] slots::at(base,i)<=hi)==(i<n) by {}
    if n>0 {
        let k=(n-1) as nat;assert(k<1024 && slots::at(base,k)<=hi);
    }
}
pub open spec fn safe(eof:nat,lo:nat,hi:nat,dw:nat,dc:nat)->bool {
    clear(eof+1000000000,lo,hi,dw) && clear(eof+1400000000,lo,hi,dc)
}
pub proof fn same_phase(eof:nat,w:nat,c:nat,actual:(nat,nat),lo:nat,hi:nat,
    left_probe:nat,right_probe:nat,dw:nat,dc:nat)
    requires w<1024,c<1024,lo<=left_probe<=hi,lo<=right_probe<=hi,dw>=125000,dc>=125000,
        safe(eof,lo,hi,dw,dc),
        a::on_time(slots::at(eof+1000000000,w),slots::at(eof+1400000000,c),actual,dw,dc),
    ensures p::phase(actual.0,actual.1,left_probe)==p::phase(dispatch(eof,w,c).0,dispatch(eof,w,c).1,right_probe),
{
    clear_exact(eof+1000000000,lo,hi,dw);clear_exact(eof+1400000000,lo,hi,dc);
    assert(!(slots::at(eof+1000000000,w)<=hi && lo<slots::at(eof+1000000000,w)+dw));
    assert(!(slots::at(eof+1400000000,c)<=hi && lo<slots::at(eof+1400000000,c)+dc));
}

// Compare the reached real sampler to the public-clock port, even if the
// probe linearizes at different points of its bracket in the two runs.
pub type Bracket<L>=spec_fn(L)->(nat,nat,nat); // low, high, real linearization
pub open spec fn failed<L,S>(ls:crate::wake_order::Source<L,S>,t:L,clock:a::Driver<S>,
    bracket:Bracket<L>,eof:nat,actual:(nat,nat),d:Seq<u8>,used:nat,dw:nat,dc:nat,n:nat)->bool decreases n,
{
    n>0 && ((ls.next)(t)!=(clock.next)((ls.project)(t)) || match (ls.next)(t) {
        None=>false,Some((now,cmd))=>{
            let (lo,hi,real_at)=bracket(t);let r=(ls.reply)(t);let u=(ls.advance)(t);
            ||| !(lo<=now<=hi && lo<=real_at<=hi) || !safe(eof,lo,hi,dw,dc)
            ||| r!=p::result(d,used,p::phase(actual.0,actual.1,real_at),cmd)
            ||| (ls.project)(u)!=(clock.receive)((ls.project)(t),r)
            ||| failed(ls,u,clock,bracket,eof,actual,d,used+p::consumed(r),dw,dc,(n-1) as nat)
        }
    })
}
pub proof fn bracket_match<L,S>(ls:crate::wake_order::Source<L,S>,t:L,clock:a::Driver<S>,
    bracket:Bracket<L>,eof:nat,actual:(nat,nat),d:Seq<u8>,z:sim::Private<S>,dw:nat,dc:nat,n:nat)
    requires z.w<1024,z.c<1024,dw>=125000,dc>=125000,
        a::on_time(slots::at(eof+1000000000,z.w),slots::at(eof+1400000000,z.c),actual,dw,dc),
        (ls.project)(t)==z.state,!failed(ls,t,clock,bracket,eof,actual,d,z.used,dw,dc,n),
    ensures (ls.project)(crate::wake_order::finish(ls,t,n))==
        crate::wake_order::finish(sim::source(driver(eof,clock),d),z,n).state,
    decreases n,
{
    if n>0 {
        if let Some((now,cmd))=(ls.next)(t) {
            let (lo,hi,real_at)=bracket(t);
            same_phase(eof,z.w,z.c,actual,lo,hi,real_at,now,dw,dc);
            meaning(eof,now,z.w,z.c);
            let mapped=driver(eof,clock);
            assert((ls.reply)(t)==sim::protected_reply(mapped,z,d));
            bracket_match(ls,(ls.advance)(t),clock,bracket,eof,actual,d,(sim::source(mapped,d).advance)(z),dw,dc,(n-1) as nat);
        }
    }
}
}

verus! {
// The three public sample times lie halfway between successive scheduled
// slots. Kernel calls can move within the rest of that half-slot.
pub proof fn diagnostic(eof:nat,offset:nat,lo:nat,hi:nat)
    requires offset==1127875000 || offset==1191875000 || offset==1528125000,
        eof+offset<=lo<=hi<eof+offset+125000,
    ensures safe(eof,lo,hi,125000,125000),
        progress(eof,lo)==progress(eof,hi),
        progress(eof,lo)==(if offset==1127875000 {513nat} else if offset==1191875000 {769nat} else {1539nat}),
{}
}

verus! {
pub open spec fn decision(wt:nat,ct:nat,t1:nat,t2:nat,t3:nat)->sim::History {
    if t1>=wt {
        if t3>=ct {sim::History::DataThenClosed} else {sim::History::DataThenOpen}
    } else if t2>=wt {sim::History::EmptyThenData} else {sim::History::EmptyTwice}
}
pub open spec fn window(eof:nat,x:nat,y:nat,z:nat)->bool {
    &&& eof+1127875000<=x<=eof+1128125000
    &&& eof+1191875000<=y<=eof+1192125000
    &&& eof+1528125000<=z<=eof+1528375000
}
pub open spec fn risk(w:nat,c:nat)->bool {
    w==512 || w==768 || (w<512 && c==513)
}
pub proof fn two_cuts(eof:nat,w:nat,c:nat,actual:(nat,nat),x:nat,y:nat,z:nat)
    requires w<1024,c<1024,window(eof,x,y,z),
        a::on_time(slots::at(eof+1000000000,w),slots::at(eof+1400000000,c),actual,125000,125000),
    ensures !risk(w,c) ==> decision(actual.0,actual.1,x,y,z)==sim::history(w,c,true),
{}
pub proof fn attained(eof:nat,w:nat,c:nat)
    requires w<1024,c<1024,
    ensures ({
        let wt=slots::at(eof+1000000000,w);let ct=slots::at(eof+1400000000,c);
        let (sw,sc)=dispatch(eof,w,c);
        let x=eof+1127875000;let y=eof+1191875000;let z=eof+1528125000;
        (decision(wt,ct,x+125000,y+125000,z+125000)!=decision(sw,sc,x+125000,y+125000,z+125000))==risk(w,c)
    }),
{}
pub open spec fn risk_set()->crate::release_jitter::Test { |w:nat,c:nat| risk(w,c) }
proof fn risk_row(w:nat,n:nat)
    ensures crate::release_jitter::line(0,n,|c:nat| risk(w,c))==
        (if w==512 || w==768 {n} else if w<512 && n>513 {1nat} else {0nat}),
    decreases n,
{ if n>0 {risk_row(w,(n-1) as nat);} }
proof fn risk_rows(n:nat)
    ensures crate::release_jitter::grid(0,n,slots::domain().close,risk_set())==
        sim::take(n,512)+(if n>512 {1024nat} else {0nat})+(if n>768 {1024nat} else {0nat}),
    decreases n,
{
    if n>0 {
        let w=(n-1) as nat;risk_rows(w);risk_row(w,1024);
        assert((|c:nat| risk_set()((0+n-1) as nat,c)) =~= (|c:nat| risk(w,c)));
        assert(crate::release_jitter::grid(0,n,slots::domain().close,risk_set())==
            crate::release_jitter::grid(0,w,slots::domain().close,risk_set())+crate::release_jitter::line(0,1024,|c:nat| risk(w,c)));
    }
}

// Charge failures of the original joint-view reconstruction separately.
// The test can see the release indices at the end, after choosing probes.
pub proof fn two_votes(left:a::Full<sim::History>,right:a::Full<sim::History>,
    extra:crate::release_jitter::Test,test:spec_fn(nat,nat,sim::History)->bool)
    requires forall|w:nat,c:nat| w<1024 && c<1024 && !extra(w,c) && !risk(w,c) ==>
        (#[trigger] left(w,c))==right(w,c),
    ensures ({
        let t=slots::domain();
        let l=crate::release_jitter::count(t,|w:nat,c:nat| test(w,c,left(w,c)));
        let r=crate::release_jitter::count(t,|w:nat,c:nat| test(w,c,right(w,c)));
        let cost=crate::release_jitter::count(t,extra)+2560;
        &&& l<=r+cost && r<=l+cost
    }),
{
    use crate::release_jitter as j;
    let t=slots::domain();
    let l=|w:nat,c:nat| test(w,c,left(w,c));let r=|w:nat,c:nat| test(w,c,right(w,c));
    let diff=|w:nat,c:nat| l(w,c)!=r(w,c);
    let union=|w:nat,c:nat| extra(w,c)||risk(w,c);
    assert(j::shared(t,t)==t);j::padded(t,t,l,r,diff);
    crate::recipient_schedule::grid_order(0,1024,t.close,diff,union);
    a::union_grid(0,1024,t.close,extra,risk_set());risk_rows(1024);
    assert(union =~= (|w:nat,c:nat| extra(w,c)||risk_set()(w,c)));
    assert(j::count(t,risk_set())==2560);
}
}

verus! {
pub type Cuts=a::Full<(nat,nat,nat)>;
pub open spec fn transcript(times:a::Delay,cuts:Cuts)->a::Full<sim::History> {
    |w:nat,c:nat| {
        let (wt,ct)=times(w,c);let (x,y,z)=cuts(w,c);
        decision(wt,ct,x,y,z)
    }
}
// Only the selected second probe is reached. The other potential time
// is filled in at its public target, without imposing a condition on it.
pub open spec fn reached(eof:nat,times:(nat,nat),cuts:(nat,nat,nat))->bool {
    let (x,y,z)=cuts;
    if x>=times.0 {window(eof,x,eof+1191875000,z)} else {window(eof,x,y,eof+1528125000)}
}
proof fn reached_cuts(eof:nat,w:nat,c:nat,times:(nat,nat),cuts:(nat,nat,nat))
    requires w<1024,c<1024,reached(eof,times,cuts),
        a::on_time(slots::at(eof+1000000000,w),slots::at(eof+1400000000,c),times,125000,125000),
    ensures !risk(w,c) ==> decision(times.0,times.1,cuts.0,cuts.1,cuts.2)==sim::history(w,c,true),
{
    let (x,y,z)=cuts;
    if x>=times.0 {two_cuts(eof,w,c,times,x,eof+1191875000,z);}
    else {two_cuts(eof,w,c,times,x,y,eof+1528125000);}
}
pub proof fn diagnostic_votes(eof:nat,actual:a::Delay,lc:Cuts,rc:Cuts,test:spec_fn(nat,nat,sim::History)->bool)
    ensures ({
        let nominal=|w:nat,c:nat| dispatch(eof,w,c);
        let l=transcript(actual,lc);let r=transcript(nominal,rc);let d=slots::domain();
        let extra=|w:nat,c:nat| {
            ||| !reached(eof,actual(w,c),lc(w,c)) || !reached(eof,nominal(w,c),rc(w,c))
            ||| !a::on_time(slots::at(eof+1000000000,w),slots::at(eof+1400000000,c),actual(w,c),125000,125000)
        };
        let x=crate::release_jitter::count(d,|w:nat,c:nat| test(w,c,l(w,c)));
        let y=crate::release_jitter::count(d,|w:nat,c:nat| test(w,c,r(w,c)));
        let cost=crate::release_jitter::count(d,extra)+2560;
        &&& x<=y+cost && y<=x+cost
    }),
{
    let nominal=|w:nat,c:nat| dispatch(eof,w,c);
    let l=transcript(actual,lc);let r=transcript(nominal,rc);
    let extra=|w:nat,c:nat| {
        ||| !reached(eof,actual(w,c),lc(w,c)) || !reached(eof,nominal(w,c),rc(w,c))
        ||| !a::on_time(slots::at(eof+1000000000,w),slots::at(eof+1400000000,c),actual(w,c),125000,125000)
    };
    assert forall|w:nat,c:nat| w<1024 && c<1024 && !extra(w,c) && !risk(w,c)
        implies (#[trigger] l(w,c))==r(w,c) by {
        reached_cuts(eof,w,c,actual(w,c),lc(w,c));reached_cuts(eof,w,c,nominal(w,c),rc(w,c));
    }
    two_votes(l,r,extra,test);
}
}

verus! {
pub enum ProbeState { First, Recount, Readiness, Done(sim::History) }
pub open spec fn policy(x:nat,y:nat,z:nat)->a::Driver<ProbeState> {
    a::Driver{
        next:|s:ProbeState| match s {
            ProbeState::First=>Some((x,p::Cmd::Count)),ProbeState::Recount=>Some((y,p::Cmd::Count)),
            ProbeState::Readiness=>Some((z,p::Cmd::Ready)),ProbeState::Done(_)=>None,
        },
        receive:|s:ProbeState,r:p::Reply| match s {
            ProbeState::First=>if r==p::Reply::Count(0) {ProbeState::Recount} else {ProbeState::Readiness},
            ProbeState::Recount=>ProbeState::Done(if r==p::Reply::Count(0) {sim::History::EmptyTwice} else {sim::History::EmptyThenData}),
            ProbeState::Readiness=>ProbeState::Done(if r==p::Reply::Ready(true,true) {sim::History::DataThenClosed} else {sim::History::DataThenOpen}),
            _=>s,
        },
    }
}
pub proof fn policy_trace(x:nat,y:nat,z:nat,wt:nat,ct:nat,d:Seq<u8>)
    requires x<=y,x<=z,wt<=ct,d.len()>0,
    ensures sim::ordered(policy(x,y,z)),
        a::drive(policy(x,y,z),ProbeState::First,d,0,0,wt,ct,2)==ProbeState::Done(decision(wt,ct,x,y,z)),
{
    reveal_with_fuel(a::drive,3);
    let f=policy(x,y,z);
    assert forall|s:ProbeState,r:p::Reply| #![trigger (f.receive)(s,r)] match
        ((f.next)(s),(f.next)((f.receive)(s,r))) {
            (Some((a,_)),Some((b,_)))=>a<=b,_=>true
        } by {match s {ProbeState::First=>{},ProbeState::Recount=>{},ProbeState::Readiness=>{},_=>{}}}
}
}
