//! Public retirement timing and host tests of complete or stopped histories.
use vstd::prelude::*;

verus! {
pub enum Result { Interrupted(nat), Completed, Error }
pub struct Call { pub elapsed:nat, pub result:Result }
pub struct Timer { pub remaining:nat, pub elapsed:nat, pub failed:bool }

// When the kernel returns a remainder, elapsed time plus that remainder
// covers the duration requested. No upper bound on scheduling delay is used.
pub open spec fn permits(s:Timer, c:Call)->bool {
    !s.failed && s.remaining>0 && match c.result {
        Result::Interrupted(left)=>s.remaining<=c.elapsed+left,
        Result::Completed=>s.remaining<=c.elapsed,
        Result::Error=>true,
    }
}
// The positive ns_to_timespec64 branch in the measured guest uses the high
// half of an unsigned 64x64 multiply. These divisions model its two shifts.
pub open spec fn guest_seconds(ns:nat)->nat {
    ((ns/512)*0x44b82fa09b5a53/0x10000000000000000)/2048
}
pub proof fn guest_timespec(ns:nat)
    requires 0<ns<=0x7fffffffffffffff
    ensures ({
        let sec=guest_seconds(ns);
        &&& (ns/512)*0x44b82fa09b5a53 < 0x100000000000000000000000000000000nat
        &&& sec == ns/1000000000
        &&& sec*1000000000<=ns
        &&& 0<=ns-sec*1000000000<1000000000
        &&& sec*1000000000+(ns-sec*1000000000)==ns
    })
{
    let q=ns/1000000000;
    let y=ns/512;
    let product=y*0x44b82fa09b5a53;
    let scale=0x8000000000000000000nat; // 2^75
    assert(512*y<=ns<512*(y+1));
    assert(1000000000*q<=ns<1000000000*(q+1));
    assert(q<=9223372036);
    assert(1953125*q<=y<1953125*(q+1));
    assert(scale*q<=product<scale*(q+1));
    let high=product/0x10000000000000000;
    assert(0x10000000000000000*high<=product<0x10000000000000000*(high+1));
    assert(2048*q<=high<2048*(q+1));
    assert(high/2048==q);
}

// common_nsleep_timens saturates on the seconds field before adding nanoseconds.
pub open spec fn guest_request(sec:nat,nsec:nat)->nat {
    if sec>0x225c17d03 {0x7fffffffffffffff} else {sec*1000000000+nsec}
}
pub proof fn guest_retry_request(ns:nat)
    requires 0<ns<=0x7fffffffffffffff
    ensures ({
        let sec=guest_seconds(ns);
        let nsec=(ns-sec*1000000000) as nat;
        let request=guest_request(sec,nsec);
        &&& ns<=request<=0x7fffffffffffffff
        &&& (ns<9223372036000000000 ==> request==ns)
        &&& (ns>=9223372036000000000 ==> request==0x7fffffffffffffff)
    })
{
    guest_timespec(ns);
}

// A successful native copy of this positive remainder supplies the
// interruption premise when the stored expiry covers the requested sleep.
pub proof fn interrupted_copyout(s:Timer,start:nat,sample:nat,finish:nat,expiry:nat)
    requires !s.failed,s.remaining>0,start<=sample<=finish,start+s.remaining<=expiry,
        sample<expiry<=0x7fffffffffffffff,
    ensures ({
        let ns=(expiry-sample) as nat;
        let sec=guest_seconds(ns);
        let nsec=(ns-sec*1000000000) as nat;
        &&& nsec<1000000000
        &&& permits(s,Call{elapsed:(finish-start) as nat,result:Result::Interrupted(sec*1000000000+nsec)})
    })
{
    guest_timespec((expiry-sample) as nat);
}

// Signed comparison on the wrapped sum of two nonnegative s64 operands.
pub open spec fn capped_expiry(a:nat,b:nat)->nat {
    let bits=a+b;
    let signed=if bits<=0x7fffffffffffffffnat {bits as int} else {bits as int-0x10000000000000000int};
    if signed<(if a>b {a} else {b}) as int {0x7fffffffffffffffnat} else {bits}
}
proof fn relative_expiry_covers(arm:nat,remaining:nat,slack:nat)
    requires arm+remaining<=0x7fffffffffffffff, slack<=0x7fffffffffffffff,
    ensures arm+remaining<=capped_expiry(capped_expiry(arm,remaining),slack)<=0x7fffffffffffffff,
{}

pub proof fn relative_copyout(s:Timer,arm:nat,sample:nat,finish:nat,slack:nat)
    requires !s.failed,s.remaining>0,arm+s.remaining<=0x7fffffffffffffff,slack<=0x7fffffffffffffff,
        arm<=sample<=finish,sample<capped_expiry(capped_expiry(arm,s.remaining),slack),
    ensures ({
        let expiry=capped_expiry(capped_expiry(arm,s.remaining),slack);
        let ns=(expiry-sample) as nat;
        let sec=guest_seconds(ns);
        let nsec=(ns-sec*1000000000) as nat;
        &&& arm+s.remaining<=expiry<=0x7fffffffffffffff
        &&& nsec<1000000000
        &&& permits(s,Call{elapsed:(finish-arm) as nat,result:Result::Interrupted(sec*1000000000+nsec)})
    })
{
    hide(guest_seconds);
    hide(permits);
    relative_expiry_covers(arm,s.remaining,slack);
    interrupted_copyout(s,arm,sample,finish,capped_expiry(capped_expiry(arm,s.remaining),slack));
}

// Queue dispatch compares the base-adjusted sample to the soft expiry.
// The overdue remainder path compares its clock sample to the hard expiry.
pub proof fn relative_completion(s:Timer,arm:nat,sample:nat,base_offset:int,finish:nat,
                                 slack:nat,from_queue:bool)
    requires !s.failed, 0<s.remaining, arm+s.remaining <= 0x7fffffffffffffff,
        slack<=0x7fffffffffffffff,
        0<=sample+base_offset<=0x7fffffffffffffff, sample+base_offset<=finish,
        !from_queue ==> base_offset==0,
        (if from_queue {capped_expiry(arm,s.remaining)}
         else {capped_expiry(capped_expiry(arm,s.remaining),slack)}) <= sample+base_offset,
    ensures permits(s,Call{elapsed:(finish-arm) as nat,result:Result::Completed})
{}

// A spurious wake rearms with the previous soft expiry and hard-minus-soft
// slack. A restart_syscall uses the saved hard expiry with zero slack.
pub enum Rearm { SpuriousWake, RestartSyscall }
pub struct Deadlines { pub soft:nat, pub hard:nat }
pub open spec fn rearmed(d:Deadlines,events:Seq<Rearm>)->Deadlines
    decreases events.len()
{
    if events.len()==0 {d} else {
        let soft=match events[0] { Rearm::SpuriousWake=>d.soft, Rearm::RestartSyscall=>d.hard };
        let slack=(d.hard-soft) as nat;
        rearmed(Deadlines{soft,hard:capped_expiry(soft,slack)},events.skip(1))
    }
}
pub proof fn absolute_deadlines(d:Deadlines,events:Seq<Rearm>)
    requires d.soft<=d.hard<=0x7fffffffffffffff
    ensures d.soft<=rearmed(d,events).soft<=d.hard, rearmed(d,events).hard==d.hard
    decreases events.len()
{
    reveal_with_fuel(rearmed,2);
    if events.len()>0 {
        let soft=match events[0] { Rearm::SpuriousWake=>d.soft, Rearm::RestartSyscall=>d.hard };
        let hard=capped_expiry(soft,(d.hard-soft) as nat);
        assert(hard==d.hard);
        absolute_deadlines(Deadlines{soft,hard},events.skip(1));
    }
}

// One user-visible relative call, including any finite sequence of internal
// rearms, refines the retirement model on completion or positive copyout.
pub proof fn rearmed_call(s:Timer,arm:nat,slack:nat,events:Seq<Rearm>,
                          sample:nat,finish:nat,callback:bool)
    requires !s.failed, 0<s.remaining, arm+s.remaining <= 0x7fffffffffffffff,
        slack<=0x7fffffffffffffff, arm<=sample<=finish, sample<=0x7fffffffffffffff,
        callback ==> rearmed(Deadlines{soft:arm+s.remaining,
            hard:capped_expiry(arm+s.remaining,slack)},events).soft<=sample,
    ensures ({
        let soft=capped_expiry(arm,s.remaining);
        let d=rearmed(Deadlines{soft,hard:capped_expiry(soft,slack)},events);
        let ns=(d.hard-sample) as nat;
        let sec=guest_seconds(ns);
        let nsec=(ns-sec*1000000000) as nat;
        let result=if callback || sample>=d.hard {Result::Completed}
                   else {Result::Interrupted(sec*1000000000+nsec)};
        permits(s,Call{elapsed:(finish-arm) as nat,result})
    })
{
    let soft=capped_expiry(arm,s.remaining);
    let hard=capped_expiry(soft,slack);
    let initial=Deadlines{soft,hard};
    assert(soft==arm+s.remaining);
    absolute_deadlines(initial,events);
    if !callback && sample<hard {interrupted_copyout(s,arm,sample,finish,hard);}
}

pub open spec fn advance(s:Timer,c:Call)->Timer {
    Timer{remaining:match c.result {Result::Interrupted(left)=>left,_=>0},
          elapsed:s.elapsed+c.elapsed,failed:c.result is Error}
}
pub open spec fn run(s:Timer,calls:Seq<Call>)->Option<Timer> decreases calls.len() {
    if calls.len()==0 {Some(s)} else if permits(s,calls[0]) {
        run(advance(s,calls[0]),calls.skip(1))
    } else {None}
}
pub proof fn remaining_budget(s:Timer,calls:Seq<Call>,target:nat)
    requires !s.failed,s.elapsed+s.remaining>=target
    ensures match run(s,calls) {Some(end)=>end.failed || end.elapsed+end.remaining>=target,None=>true}
    decreases calls.len()
{
    reveal_with_fuel(run, 2);
    if calls.len()>0 && permits(s,calls[0]) {
        let t=advance(s,calls[0]);
        if !t.failed {remaining_budget(t,calls.skip(1),target);}
        else if calls.skip(1).len()>0 {assert(!permits(t,calls.skip(1)[0]));}
    }
}

// Every elapsed value at least as large as a positive target is reachable
// using one successful call. Together with remaining_budget this describes
// the exact set, including arbitrarily long delays.
pub proof fn arbitrary_delay(target:nat,extra:nat)
    requires target>0
    ensures run(Timer{remaining:target,elapsed:0,failed:false},
        seq![Call{elapsed:target+extra,result:Result::Completed}])
        ==Some(Timer{remaining:0,elapsed:target+extra,failed:false})
{
    reveal_with_fuel(run, 2);
}

// A causal retirement hypothesis places the completed guest sleep between
// the host launch request and the end of the first query reporting absence.
// scale_num/scale_den is an explicit upper bound on guest versus host clock
// advance over THAT interval, with optional additive uncertainty in guest ns.
pub proof fn observed_absence(calls:Seq<Call>,target:nat,end:Timer,
    launch:nat, timer_start:nat, timer_end:nat, absent_by:nat,
    scale_num:nat,scale_den:nat,uncertainty:nat)
    requires run(Timer{remaining:target,elapsed:0,failed:false},calls)==Some(end),
        !end.failed,end.remaining==0,launch<=timer_start<=timer_end<=absent_by,
        scale_den>0,
        end.elapsed*scale_den<=(timer_end-timer_start)*scale_num+uncertainty*scale_den,
    ensures target*scale_den<=(absent_by-launch)*scale_num+uncertainty*scale_den
{
    remaining_budget(Timer{remaining:target,elapsed:0,failed:false},calls,target);
    assert(target*scale_den<=end.elapsed*scale_den) by(nonlinear_arith)
        requires target<=end.elapsed;
    assert((timer_end-timer_start)*scale_num<=(absent_by-launch)*scale_num) by(nonlinear_arith)
        requires launch<=timer_start<=timer_end<=absent_by,scale_num>=0;
}

// Host inventory completes before the capture subprocess is started. The
// first departure query starts after it exits. Equal elapsed monotonic rates
// allow arbitrary fixed observer-versus-host offsets, including negative ones.
pub open spec fn encloses_session(running_end:nat,query_begin:nat,start:nat,finish:nat,offset:int)->bool {
    running_end as int<=start as int+offset && finish as int+offset<=query_begin as int
}
pub proof fn capture_window(running_end:nat,query_begin:nat,start:nat,finish:nat)
    requires start<=finish,running_end<=query_begin
    ensures
        (exists|offset:int| #[trigger] encloses_session(running_end,query_begin,start,finish,offset))
        <==> finish-start<=query_begin-running_end
{
    if finish-start<=query_begin-running_end {
        let offset=running_end as int-start as int;
        assert(encloses_session(running_end,query_begin,start,finish,offset));
    }
}

pub proof fn early_query_requires_early_setup(launch:nat,running_end:nat,query_begin:nat,
    reported:nat,start:nat,cutoff:nat,publication_delay:nat,finish:nat,threshold:nat)
    requires launch<=running_end<=query_begin<=reported,
        start+cutoff+publication_delay<=finish,
        finish-start<=query_begin-running_end,reported<=launch+threshold
    ensures (running_end-launch)+cutoff+publication_delay<=threshold
{}

// Public only after both observations are available. The second bit records
// the monitor's completed absence report by a fixed host-relative threshold.
pub struct Observation { pub ready:bool, pub absent_by:bool }
pub struct Report { pub ready:bool, pub first_absent:Option<nat>, pub finished:nat }
pub open spec fn project(r:Report, threshold:nat)->Option<Observation> {
    if r.first_absent.is_none() && r.finished<threshold {None} else {
        Some(Observation{ready:r.ready,absent_by:match r.first_absent {Some(t)=>t<=threshold,None=>false}})
    }
}
// Successful replay with a still-present enclave requires the watch horizon.
pub proof fn watch_covers(r:Report,threshold:nat,watch:nat)
    requires threshold<=watch,r.first_absent.is_some() || watch<=r.finished
    ensures project(r,threshold).is_some()
{}

// Equal-rate clocks and a strictly later guest start rule out a completed
// absence report by launch + target on the successful timer retirement path.
pub proof fn later_start(calls:Seq<Call>,target:nat,end:Timer,
    launch:nat,start:nat,finish:nat,absent:nat)
    requires run(Timer{remaining:target,elapsed:0,failed:false},calls)==Some(end),
        !end.failed,end.remaining==0,launch<start<=finish<=absent,
        end.elapsed<=finish-start,
    ensures launch+target<absent
{
    remaining_budget(Timer{remaining:target,elapsed:0,failed:false},calls,target);
}
pub struct Law { pub neither:real, pub absent_only:real, pub ready_only:real, pub both:real }
pub open spec fn normalized(p:Law)->bool {
    p.neither>=0real && p.absent_only>=0real && p.ready_only>=0real && p.both>=0real
    && p.neither+p.absent_only+p.ready_only+p.both==1real
}
pub open spec fn selected(p:Law,test:spec_fn(Observation)->bool)->real {
    (if test(Observation{ready:false,absent_by:false}) {p.neither} else {0real})
    +(if test(Observation{ready:false,absent_by:true}) {p.absent_only} else {0real})
    +(if test(Observation{ready:true,absent_by:false}) {p.ready_only} else {0real})
    +(if test(Observation{ready:true,absent_by:true}) {p.both} else {0real})
}
pub open spec fn magnitude(x:real)->real {if x>=0real {x} else {-x}}
pub open spec fn agreement()->spec_fn(Observation)->bool {|o:Observation|o.ready==o.absent_by}

pub open spec fn atom(p:Law,o:Observation)->real {
    if o.ready {if o.absent_by {p.both} else {p.ready_only}}
    else if o.absent_by {p.absent_only} else {p.neither}
}
pub open spec fn positive_cells(p:Law,q:Law)->spec_fn(Observation)->bool {
    |o:Observation|atom(p,o)>atom(q,o)
}
pub open spec fn distance(p:Law,q:Law)->real {
    (magnitude(p.neither-q.neither)+magnitude(p.absent_only-q.absent_only)
    +magnitude(p.ready_only-q.ready_only)+magnitude(p.both-q.both))/2real
}
pub proof fn four_cell_distance(p:Law,q:Law,test:spec_fn(Observation)->bool)
    requires normalized(p),normalized(q)
    ensures magnitude(selected(p,test)-selected(q,test))<=distance(p,q),
        selected(p,positive_cells(p,q))-selected(q,positive_cells(p,q))==distance(p,q),
        distance(p,q)<=magnitude((p.ready_only+p.both)-(q.ready_only+q.both))
                     +magnitude((p.absent_only+p.both)-(q.absent_only+q.both))
                     +2real*magnitude(p.both-q.both),
{}
// Charge each early report once. If those reports have zero probability,
// the joint distance is exactly the difference in readiness probabilities.
pub proof fn early_report_budget(p:Law,q:Law)
    requires normalized(p),normalized(q)
    ensures ({
        let dp=magnitude((p.ready_only+p.both)-(q.ready_only+q.both));
        let ap=p.absent_only+p.both;
        let aq=q.absent_only+q.both;
        &&& distance(p,q)<=dp+ap+aq
        &&& ap==0real && aq==0real ==> distance(p,q)==dp
    })
{}
// Exact total variation of this projection when the two marginal laws match.
// Applying the witnessing test to complete host histories gives a lower bound
// on their distinguishability whenever these are their projected laws.
pub proof fn equal_marginals(p:Law,q:Law,test:spec_fn(Observation)->bool)
    requires normalized(p),normalized(q),
        p.ready_only+p.both==q.ready_only+q.both,
        p.absent_only+p.both==q.absent_only+q.both,
    ensures
        magnitude(selected(p,test)-selected(q,test))<=2real*magnitude(p.both-q.both),
        magnitude(selected(p,agreement())-selected(q,agreement()))==2real*magnitude(p.both-q.both),
{
    let d=p.both-q.both;
    assert(p.neither-q.neither==d && p.absent_only-q.absent_only== -d && p.ready_only-q.ready_only== -d);
}

// A source row may also contain any other host observations. The two-bit
// test reads only the projection. An uncovered row has no Boolean answer.
pub struct Row<H> { pub host:H, pub report:Option<Report>, pub weight:real }
// A stopped history can end before readiness is known at all.
pub open spec fn observed(report:Option<Report>,t:nat)->Option<Observation> {
    match report { Some(r)=>project(r,t), None=>None }
}
pub open spec fn covered<H>(rows:Seq<Row<H>>,t:nat)->bool {
    forall|i:int| 0<=i<rows.len() ==> observed(#[trigger] rows[i].report,t).is_some()
}
pub open spec fn event_mass<H>(rows:Seq<Row<H>>,f:spec_fn(Row<H>)->bool)->real decreases rows.len() {
    if rows.len()==0 {0real} else {event_mass(rows.drop_last(),f)
        +if f(rows.last()) {rows.last().weight} else {0real}}
}
pub open spec fn observed_law<H>(rows:Seq<Row<H>>,t:nat)->Law decreases rows.len() {
    if rows.len()==0 {Law{neither:0real,absent_only:0real,ready_only:0real,both:0real}}
    else {
        let p=observed_law(rows.drop_last(),t);
        let x=rows.last();
        match observed(x.report,t) {
            None=>p,
            Some(o)=>Law{
                neither:p.neither+if !o.ready && !o.absent_by {x.weight} else {0real},
                absent_only:p.absent_only+if !o.ready && o.absent_by {x.weight} else {0real},
                ready_only:p.ready_only+if o.ready && !o.absent_by {x.weight} else {0real},
                both:p.both+if o.ready && o.absent_by {x.weight} else {0real},
            },
        }
    }
}
pub open spec fn lift<H>(t:nat,test:spec_fn(Observation)->bool)->spec_fn(Row<H>)->bool {
    |x:Row<H>|match observed(x.report,t) {Some(o)=>test(o),None=>false}
}
pub proof fn projection_mass<H>(rows:Seq<Row<H>>,t:nat,test:spec_fn(Observation)->bool)
    requires covered(rows,t)
    ensures selected(observed_law(rows,t),test)==event_mass(rows,lift(t,test))
    decreases rows.len()
{
    if rows.len()>0 {
        let x=rows.last();
        assert(x==rows[rows.len()-1]);
        assert forall|i:int| 0<=i<rows.drop_last().len()
            implies observed(#[trigger] rows.drop_last()[i].report,t).is_some() by {
            assert(rows.drop_last()[i]==rows[i]);
        }
        projection_mass(rows.drop_last(),t,test);
        let o=observed(x.report,t).unwrap();
        let canonical=Observation{ready:o.ready,absent_by:o.absent_by};
        assert(canonical==o);
        if o.ready {if o.absent_by {} else {}} else {if o.absent_by {} else {}}
    }
}
pub proof fn host_witness<H,J>(left:Seq<Row<H>>,right:Seq<Row<J>>,t:nat)
    requires covered(left,t),covered(right,t),
        normalized(observed_law(left,t)),normalized(observed_law(right,t)),
        ({ let p=observed_law(left,t); let q=observed_law(right,t);
           p.ready_only+p.both==q.ready_only+q.both && p.absent_only+p.both==q.absent_only+q.both }),
    ensures magnitude(event_mass(left,lift(t,agreement()))-event_mass(right,lift(t,agreement())))
        ==2real*magnitude(observed_law(left,t).both-observed_law(right,t).both)
{
    projection_mass(left,t,agreement());
    projection_mass(right,t,agreement());
    equal_marginals(observed_law(left,t),observed_law(right,t),agreement());
}

// For any one full-host test, x and y are its two conditional acceptance
// probabilities within a cell. Only shared mass pays the conditional error.
pub open spec fn overlap(p:real,q:real)->real {if p<q {p} else {q}}
pub open spec fn excess(p:real,q:real)->real {if p>q {p-q} else {0real}}
proof fn conditional_cell(p:real,q:real,x:real,y:real,e:real)
    requires p>=0real,q>=0real,0real<=x<=1real,0real<=y<=1real,(p>0real && q>0real ==> magnitude(x-y)<=e)
    ensures p*x-q*y<=excess(p,q)+overlap(p,q)*e,
            q*y-p*x<=excess(q,p)+overlap(p,q)*e
{
    if p==0real || q==0real {
        assert(0real<=p*x<=p && 0real<=q*y<=q) by(nonlinear_arith)
            requires p>=0real,q>=0real,0real<=x<=1real,0real<=y<=1real;
    } else if p>=q {
        assert(p*x-q*y==(p-q)*x+q*(x-y)) by(nonlinear_arith);
        assert((p-q)*x<=p-q && (p-q)*x>=0real) by(nonlinear_arith)
            requires p>=q,0real<=x<=1real;
        assert(-(q*e)<=q*(x-y)<=q*e) by(nonlinear_arith)
            requires q>=0real,-e<=x-y<=e;
    } else {
        assert(p*x-q*y==p*(x-y)-(q-p)*y) by(nonlinear_arith);
        assert((q-p)*y<=q-p && (q-p)*y>=0real) by(nonlinear_arith)
            requires q>=p,0real<=y<=1real;
        assert(-(p*e)<=p*(x-y)<=p*e) by(nonlinear_arith)
            requires p>=0real,-e<=x-y<=e;
    }
}
pub open spec fn mixture(p:Law,x:Law)->real {
    p.neither*x.neither+p.absent_only*x.absent_only+p.ready_only*x.ready_only+p.both*x.both
}
pub open spec fn residual(p:Law,q:Law,e:Law)->real {
    overlap(p.neither,q.neither)*e.neither+overlap(p.absent_only,q.absent_only)*e.absent_only
    +overlap(p.ready_only,q.ready_only)*e.ready_only+overlap(p.both,q.both)*e.both
}
pub proof fn full_test_bound(p:Law,q:Law,x:Law,y:Law,e:Law)
    requires normalized(p),normalized(q),
        forall|o:Observation| 0real<=#[trigger] atom(x,o)<=1real && 0real<=#[trigger] atom(y,o)<=1real
            && magnitude(atom(x,o)-atom(y,o))<=#[trigger] atom(e,o),
    ensures magnitude(mixture(p,x)-mixture(q,y))<=distance(p,q)+residual(p,q,e)
{
    let a=Observation{ready:false,absent_by:false};
    let b=Observation{ready:false,absent_by:true};
    let c=Observation{ready:true,absent_by:false};
    let d=Observation{ready:true,absent_by:true};
    conditional_cell(atom(p,a),atom(q,a),atom(x,a),atom(y,a),atom(e,a));
    conditional_cell(atom(p,b),atom(q,b),atom(x,b),atom(y,b),atom(e,b));
    conditional_cell(atom(p,c),atom(q,c),atom(x,c),atom(y,c),atom(e,c));
    conditional_cell(atom(p,d),atom(q,d),atom(x,d),atom(y,d),atom(e,d));
}
pub open spec fn in_cell<H>(t:nat,o:Observation,test:spec_fn(H,Option<Report>)->bool)->spec_fn(Row<H>)->bool {
    |r:Row<H>| observed(r.report,t)==Some(o) && test(r.host,r.report)
}
pub open spec fn host_test<H>(test:spec_fn(H,Option<Report>)->bool)->spec_fn(Row<H>)->bool {|r:Row<H>|test(r.host,r.report)}
pub open spec fn hits<H>(rows:Seq<Row<H>>,t:nat,test:spec_fn(H,Option<Report>)->bool)->Law {
    Law{
        neither:event_mass(rows,in_cell(t,Observation{ready:false,absent_by:false},test)),
        absent_only:event_mass(rows,in_cell(t,Observation{ready:false,absent_by:true},test)),
        ready_only:event_mass(rows,in_cell(t,Observation{ready:true,absent_by:false},test)),
        both:event_mass(rows,in_cell(t,Observation{ready:true,absent_by:true},test)),
    }
}
proof fn partition<H>(rows:Seq<Row<H>>,t:nat,test:spec_fn(H,Option<Report>)->bool)
    requires covered(rows,t)
    ensures ({let h=hits(rows,t,test); h.neither+h.absent_only+h.ready_only+h.both==event_mass(rows,host_test(test))})
    decreases rows.len()
{
    if rows.len()>0 {
        let x=rows.last();
        assert(x==rows[rows.len()-1]);
        assert forall|i:int| 0<=i<rows.drop_last().len()
            implies observed(#[trigger] rows.drop_last()[i].report,t).is_some() by {
            assert(rows.drop_last()[i]==rows[i]);
        }
        partition(rows.drop_last(),t,test);
        let o=observed(x.report,t).unwrap();
        assert(o==Observation{ready:o.ready,absent_by:o.absent_by});
        if o.ready {if o.absent_by {} else {}} else {if o.absent_by {} else {}}
    }
}
pub open spec fn rates_fit(p:Law,x:Law,h:Law)->bool {
    forall|o:Observation| 0real<=#[trigger] atom(x,o)<=1real &&
        atom(p,o)*atom(x,o)==atom(h,o)
}
proof fn recover_mass<H>(rows:Seq<Row<H>>,t:nat,test:spec_fn(H,Option<Report>)->bool,x:Law)
    requires covered(rows,t),rates_fit(observed_law(rows,t),x,hits(rows,t,test))
    ensures mixture(observed_law(rows,t),x)==event_mass(rows,host_test(test))
{
    partition(rows,t,test);
    let p=observed_law(rows,t);
    let h=hits(rows,t,test);
    assert forall|o:Observation| #[trigger] atom(p,o)*atom(x,o)==atom(h,o) by {}
    assert(atom(x,Observation{ready:false,absent_by:false})==x.neither);
    assert(atom(x,Observation{ready:false,absent_by:true})==x.absent_only);
    assert(atom(x,Observation{ready:true,absent_by:false})==x.ready_only);
    assert(atom(x,Observation{ready:true,absent_by:true})==x.both);
}
pub proof fn host_test_residual<H>(left:Seq<Row<H>>,right:Seq<Row<H>>,t:nat,test:spec_fn(H,Option<Report>)->bool,x:Law,y:Law,e:Law)
    requires covered(left,t),covered(right,t),
        normalized(observed_law(left,t)),normalized(observed_law(right,t)),
        rates_fit(observed_law(left,t),x,hits(left,t,test)),rates_fit(observed_law(right,t),y,hits(right,t,test)),
        forall|o:Observation| magnitude(#[trigger] atom(x,o)-#[trigger] atom(y,o))<=#[trigger] atom(e,o),
    ensures magnitude(event_mass(left,host_test(test))-event_mass(right,host_test(test)))
        <=distance(observed_law(left,t),observed_law(right,t))+residual(observed_law(left,t),observed_law(right,t),e)
{
    recover_mass(left,t,test,x);
    recover_mass(right,t,test,y);
    full_test_bound(observed_law(left,t),observed_law(right,t),x,y,e);
}
pub open spec fn sum_cells(p:Law)->real {p.neither+p.absent_only+p.ready_only+p.both}
pub open spec fn total<H>(rows:Seq<Row<H>>)->real {event_mass(rows,|r:Row<H>|true)}
pub open spec fn nonnegative<H>(rows:Seq<Row<H>>)->bool {
    forall|i:int| 0<=i<rows.len() ==> (#[trigger] rows[i]).weight>=0real
}

// Unclassified rows retain their full host history. Their accepted mass
// lies between zero and their total mass, without conditioning on completion.
proof fn unclassified_mass<H>(rows:Seq<Row<H>>,t:nat,test:spec_fn(H,Option<Report>)->bool)
    requires nonnegative(rows)
    ensures ({
        let p=observed_law(rows,t);
        let known=sum_cells(hits(rows,t,test));
        &&& 0real<=event_mass(rows,host_test(test))-known<=total(rows)-sum_cells(p)
        &&& 0real<=hits(rows,t,test).neither<=p.neither
        &&& 0real<=hits(rows,t,test).absent_only<=p.absent_only
        &&& 0real<=hits(rows,t,test).ready_only<=p.ready_only
        &&& 0real<=hits(rows,t,test).both<=p.both
    })
    decreases rows.len()
{
    if rows.len()>0 {
        let x=rows.last();
        assert(x==rows[rows.len()-1]);
        assert forall|i:int| 0<=i<rows.drop_last().len() implies (#[trigger] rows.drop_last()[i]).weight>=0real
            by {assert(rows.drop_last()[i]==rows[i]);}
        unclassified_mass(rows.drop_last(),t,test);
        match observed(x.report,t) {
            Some(o)=>{
                assert(o==Observation{ready:o.ready,absent_by:o.absent_by});
                if o.ready {if o.absent_by {} else {}} else {if o.absent_by {} else {}}
            },
            None=>{},
        }
    }
}

pub open spec fn rate(hit:real,mass:real)->real {if mass>0real {hit/mass} else {0real}}
pub open spec fn conditional_rates(p:Law,h:Law)->Law {
    Law{neither:rate(h.neither,p.neither),absent_only:rate(h.absent_only,p.absent_only),
        ready_only:rate(h.ready_only,p.ready_only),both:rate(h.both,p.both)}
}
proof fn cell_rate(hit:real,mass:real)
    requires 0real<=hit<=mass
    ensures 0real<=rate(hit,mass)<=1real,mass*rate(hit,mass)==hit
{
    if mass>0real {
        assert(mass*(hit/mass)==hit) by(nonlinear_arith) requires mass>0real;
        assert(0real<=hit/mass<=1real) by(nonlinear_arith) requires 0real<=hit<=mass,mass>0real,mass*(hit/mass)==hit;
    }
}
pub proof fn stopped_rates_fit<H>(rows:Seq<Row<H>>,t:nat,test:spec_fn(H,Option<Report>)->bool)
    requires nonnegative(rows)
    ensures ({let p=observed_law(rows,t);let h=hits(rows,t,test);rates_fit(p,conditional_rates(p,h),h)})
{
    unclassified_mass(rows,t,test);
    let p=observed_law(rows,t);
    let h=hits(rows,t,test);
    cell_rate(h.neither,p.neither);
    cell_rate(h.absent_only,p.absent_only);
    cell_rate(h.ready_only,p.ready_only);
    cell_rate(h.both,p.both);
}

pub open spec fn shared_cells(p:Law,q:Law)->real {
    overlap(p.neither,q.neither)+overlap(p.absent_only,q.absent_only)
        +overlap(p.ready_only,q.ready_only)+overlap(p.both,q.both)
}
pub open spec fn bounded_rates<H>(left:Seq<Row<H>>,right:Seq<Row<H>>,t:nat,test:spec_fn(H,Option<Report>)->bool,e:Law)->bool {
    let p=observed_law(left,t);
    let q=observed_law(right,t);
    let x=conditional_rates(p,hits(left,t,test));
    let y=conditional_rates(q,hits(right,t,test));
    forall|o:Observation| atom(p,o)>0real && atom(q,o)>0real ==>
        magnitude(#[trigger] atom(x,o)-#[trigger] atom(y,o))<=#[trigger] atom(e,o)
}
pub proof fn stopped_host_test<H>(left:Seq<Row<H>>,right:Seq<Row<H>>,t:nat,test:spec_fn(H,Option<Report>)->bool,e:Law)
    requires nonnegative(left),nonnegative(right),total(left)==total(right),
        bounded_rates(left,right,t,test,e),
    ensures ({
        let p=observed_law(left,t);
        let q=observed_law(right,t);
        magnitude(event_mass(left,host_test(test))-event_mass(right,host_test(test)))
            <=total(left)-shared_cells(p,q)+residual(p,q,e)
    })
{
    unclassified_mass(left,t,test);
    unclassified_mass(right,t,test);
    let p=observed_law(left,t);
    let q=observed_law(right,t);
    stopped_rates_fit(left,t,test);
    stopped_rates_fit(right,t,test);
    let x=conditional_rates(p,hits(left,t,test));
    let y=conditional_rates(q,hits(right,t,test));
    let a=Observation{ready:false,absent_by:false};
    let b=Observation{ready:false,absent_by:true};
    let c=Observation{ready:true,absent_by:false};
    let d=Observation{ready:true,absent_by:true};
    conditional_cell(atom(p,a),atom(q,a),atom(x,a),atom(y,a),atom(e,a));
    conditional_cell(atom(p,b),atom(q,b),atom(x,b),atom(y,b),atom(e,b));
    conditional_cell(atom(p,c),atom(q,c),atom(x,c),atom(y,c),atom(e,c));
    conditional_cell(atom(p,d),atom(q,d),atom(x,d),atom(y,d),atom(e,d));
}

proof fn append_mass<H>(a:Seq<Row<H>>,b:Seq<Row<H>>,test:spec_fn(Row<H>)->bool)
    ensures event_mass(a+b,test)==event_mass(a,test)+event_mass(b,test)
    decreases b.len()
{
    if b.len()==0 {assert(a+b==a);}
    else {
        assert((a+b).drop_last()==a+b.drop_last());
        assert((a+b).last()==b.last());
        append_mass(a,b.drop_last(),test);
    }
}

// A certified identical subdistribution of full stopped histories can be
// taken out of both arms before charging the remaining unclassified mass.
pub proof fn common_stopped_histories<H>(left:Seq<Row<H>>,right:Seq<Row<H>>,common:Seq<Row<H>>,
    t:nat,test:spec_fn(H,Option<Report>)->bool,e:Law)
    requires nonnegative(left),nonnegative(right),nonnegative(common),
        total(left+common)==1real,total(right+common)==1real,
        bounded_rates(left,right,t,test,e),
    ensures ({
        let p=observed_law(left,t);
        let q=observed_law(right,t);
        magnitude(event_mass(left+common,host_test(test))-event_mass(right+common,host_test(test)))
            <=1real-total(common)-shared_cells(p,q)+residual(p,q,e)
    })
{
    append_mass(left,common,|r:Row<H>|true);
    append_mass(right,common,|r:Row<H>|true);
    append_mass(left,common,host_test(test));
    append_mass(right,common,host_test(test));
    stopped_host_test(left,right,t,test,e);
}

pub proof fn stopped_witness(b:real,t:nat)
    requires 0real<=b<=1real
    ensures ({
        let completed=Row{host:(true,false),report:Some(Report{ready:true,first_absent:None,finished:t}),weight:1real-b};
        let left=seq![completed,Row{host:(false,true),report:None,weight:b}];
        let right=seq![completed,Row{host:(false,false),report:None,weight:b}];
        let test=host_test(|h:(bool,bool),_r:Option<Report>|h.1);
        &&& total(left)==1real && total(right)==1real
        &&& observed_law(left,t)==observed_law(right,t)
        &&& shared_cells(observed_law(left,t),observed_law(right,t))==1real-b
        &&& event_mass(left,test)-event_mass(right,test)==b
    })
{
    reveal_with_fuel(observed_law,3);
    reveal_with_fuel(event_mass,3);
}

// Only ready runs need a retirement-origin guarantee here. Charge any
// ready report of early absence to its run's exceptional history.
pub proof fn charge_ready_absence<H>(rows:Seq<Row<H>>,t:nat,exception:spec_fn(Row<H>)->bool)
    requires forall|i:int| 0<=i<rows.len() ==> {
        let r=#[trigger] rows[i];
        &&& r.weight>=0real
        &&& observed(r.report,t)==Some(Observation{ready:true,absent_by:true}) ==> exception(r)
    }
    ensures 0real<=observed_law(rows,t).both<=event_mass(rows,exception)
    decreases rows.len()
{
    if rows.len()>0 {
        let x=rows.last();
        assert(x==rows[rows.len()-1]);
        assert forall|i:int| 0<=i<rows.drop_last().len() implies {
            let r=#[trigger] rows.drop_last()[i];
            &&& r.weight>=0real
            &&& observed(r.report,t)==Some(Observation{ready:true,absent_by:true}) ==> exception(r)
        } by { assert(rows.drop_last()[i]==rows[i]); }
        charge_ready_absence(rows.drop_last(),t,exception);
        match observed(x.report,t) {
            Some(o)=>{ if o.ready && o.absent_by { assert(o==Observation{ready:true,absent_by:true}); } },
            None=>{},
        }
    }
}

pub open spec fn ready_mass(p:Law)->real {p.ready_only+p.both}
pub open spec fn absent_mass(p:Law)->real {p.absent_only+p.both}
pub open spec fn three_cell_distance(dr:real,da:real)->real {
    (magnitude(dr)+magnitude(da)+magnitude(dr+da))/2real
}
// Moving the joint-cell difference by b changes the four signed cell
// differences by (+b,-b,-b,+b). Normalization supplies the neither cell.
pub proof fn exceptional_cell_bound(p:Law,q:Law,ep:real,eq:real)
    requires normalized(p),normalized(q),p.both<=ep,q.both<=eq
    ensures ({
        let base=three_cell_distance(ready_mass(p)-ready_mass(q),absent_mass(p)-absent_mass(q));
        &&& magnitude(distance(p,q)-base)<=2real*magnitude(p.both-q.both)
        &&& distance(p,q)<=base+2real*(if ep>=eq {ep} else {eq})
        &&& p.both==q.both ==> distance(p,q)==base
    })
{}
// Opposite correlations are consistent with both marginal bits being fair.
pub proof fn fair_marginal_witness()
    ensures ({
        let p=Law{neither:1real/2real,absent_only:0real,ready_only:0real,both:1real/2real};
        let q=Law{neither:0real,absent_only:1real/2real,ready_only:1real/2real,both:0real};
        &&& normalized(p) && normalized(q)
        &&& p.ready_only+p.both==q.ready_only+q.both
        &&& p.absent_only+p.both==q.absent_only+q.both
        &&& selected(p,agreement())-selected(q,agreement())==1real
    })
{}
}
