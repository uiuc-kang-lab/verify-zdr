//! The shared notification callback from a frozen slot through adaptive queue reads.
use crate::{atomic_publication as slot, checkpoint_queue as q};
use vstd::prelude::*;

verus! {
pub struct State {
    pub fifo:q::Queue, pub awake:bool, pub slot:u8, pub sampled:Option<u8>, pub offered:bool,
}
pub enum Op { Wait(bool), Probe, Attempt{capacity:nat,accepted:bool}, Foreign(Seq<u8>,nat), Read, Poll }
// Physical actions carry their exact time. An observer can include other
// kernel results (errors, pending calls, clock stamps) in its event metadata.
pub struct Action<K> {pub tick:nat,pub kernel:K,pub op:Op}
pub open spec fn step(s:State,op:Op)->State {
    match op {
        Op::Wait(win) if !s.awake && !s.offered=>if win {State{awake:true,..s}}
            else {State{offered:true,..s}},
        Op::Probe if s.awake && !s.offered && s.sampled.is_none()=>{
            let (next,r)=slot::instruction(s.slot,slot::Event::Probe);
            match r {
                slot::Result::Sample(v)=>State{slot:next,sampled:v,offered:v.is_none(),..s},
                _=>s,
            }
        },
        Op::Attempt{capacity,accepted} if !s.offered && s.sampled.is_some()=>{
            let fifo=if accepted {q::advance(s.fifo,capacity,s.sampled==Some(1u8),q::Step::Send)} else {s.fifo};
            State{fifo,offered:true,..s}
        },
        Op::Foreign(bytes,cap)=>State{fifo:q::advance(s.fifo,cap,false,q::Step::Other(bytes)),..s},
        Op::Read=>State{fifo:q::advance(s.fifo,0,false,q::Step::Receive),..s},
        _=>s,
    }
}

// win is the public timer result. A miss or error closes the opportunity.
// Ready or absent is the actual cell value at probe. Mapping the cutoff
// release to this cell requires timely publication or a bound on its race.
pub proof fn callback(fifo:q::Queue,cell:u8,win:bool,cap:nat,ok:bool)
    requires cell<=3,
    ensures ({
        let s=State{fifo,awake:false,slot:cell,sampled:None,offered:false};
        let got=step(step(s,Op::Wait(win)),Op::Probe);
        let end=step(got,Op::Attempt{capacity:cap,accepted:ok});
        &&& step(s,Op::Probe)==s
        &&& got.sampled==(if win && cell<=1 {Some(cell)} else {None})
        &&& end.fifo==(if win && cell<=1 && ok {q::advance(fifo,cap,cell==1,q::Step::Send)} else {fifo})
        &&& end.offered
        &&& step(end,Op::Attempt{capacity:cap+1,accepted:true})==end
    }),
{}

// Parent samples the receiver-ready handshake before prompt input. It
// passes one absolute cutoff through private setup to both endpoints.
pub open spec fn release_schedule(origin:nat)->(nat,nat) {
    let cutoff=origin+210_000_000_000nat;
    (cutoff,cutoff+100_000_000nat)
}
pub open spec fn timed_return(origin:nat,lag:Option<nat>)->Option<nat> {
    match lag {Some(dt)=>Some(release_schedule(origin).1+dt),None=>None}
}
pub proof fn receiver_clock(origin:nat,start:nat,receipt:Option<nat>,record:Option<nat>,
    a:Option<nat>,b:Option<nat>)
    requires origin<=start,
    ensures ({
        let t=crate::receipt_delivery::both_complete(receipt,record);
        let new_cut=release_schedule(origin).0;
        let old_cut=release_schedule(start).0;
        let ready=crate::receipt_delivery::on_time(t,new_cut);
        let previous=crate::receipt_delivery::on_time(t,old_cut);
        &&& release_schedule(start).1-release_schedule(origin).1==start-origin
        &&& ready ==> previous
        &&& (previous && !ready)==(t matches Some(done) && new_cut<=done<old_cut)
        &&& (timed_return(origin,a)==timed_return(origin,b))==(a==b)
    }),
{}

// public_lower is a public lower bound on the post-authentication arm sample.
pub open spec fn enter(origin:nat,checked_at:Option<nat>)->bool {
    checked_at matches Some(t) && t<release_schedule(origin).0
}
pub proof fn late_authentication(origin:nat,public_lower:nat,arm:nat,checked_at:Option<nat>)
    requires public_lower<=arm,
        checked_at matches Some(t) ==> arm+1_000_000_000nat<=t,
    ensures public_lower>=origin+209_000_000_000nat ==> !enter(origin,checked_at),
        // Before the threshold the timing inequalities alone permit entry.
        public_lower<origin+209_000_000_000nat ==> enter(origin,Some(public_lower+1_000_000_000nat)),
{}

// The fixed x86-64 client first shifts a u64 deadline right by nine,
// takes the high half of a full product, then shifts right by eleven.
pub proof fn early_cutoff_division(d:int)
    requires 0<=d<18446744073709551616int,
    ensures ((d/512*19342813113834067int)/18446744073709551616int)/2048 == d/1000000000int,
{
    let n=d/512;
    let q=d/1000000000int;
    assert(q*1953125<=n<(q+1)*1953125);
    assert(q*37778931862957161709568int <= n*19342813113834067int);
    assert(n*19342813113834067int < (q+1)*37778931862957161709568int);
}

pub open spec fn eligible_entry(target:nat,entry:nat,d:nat)->bool {target<=entry && entry<d}

pub proof fn early_cutoff_window(d:nat,sec:nat,ns:nat)
    requires ns<1_000_000_000nat,
    ensures ({
        let permitted=sec<d/1_000_000_000nat ||
            (sec==d/1_000_000_000nat && ns<d%1_000_000_000nat);
        permitted==(exists|entry:nat| #[trigger] eligible_entry(sec*1_000_000_000nat+ns,entry,d))
    }),
{
    let target=sec*1_000_000_000nat+ns;
    if target<d {assert(eligible_entry(target,target,d));}
}

// Bounds here must already be public at the observation. An interval that
// straddles the threshold admits both branch outcomes under order alone.
pub open spec fn skip_preparation(arm:nat,d:nat)->bool {arm+1_000_000_000nat>=d}
pub proof fn early_cutoff_interval(lo:nat,hi:nat,d:nat)
    requires lo<=hi,
    ensures
        (exists|a:nat| lo<=a<=hi && #[trigger] skip_preparation(a,d))==skip_preparation(hi,d),
        (exists|a:nat| lo<=a<=hi && !(#[trigger] skip_preparation(a,d)))==!skip_preparation(lo,d),
{
    if skip_preparation(hi,d) {assert(lo<=hi<=hi);}
    if !skip_preparation(lo,d) {assert(lo<=lo<=hi);}
}
pub proof fn early_cutoff_test<H>(h:H,k:H,la:nat,ra:nat,lo:nat,hi:nat,d:nat,
    test:spec_fn(H,bool)->bool)
    requires lo<=la<=hi, lo<=ra<=hi,
    ensures test(h,skip_preparation(la,d))!=test(k,skip_preparation(ra,d))
        ==> h!=k || (!skip_preparation(lo,d) && skip_preparation(hi,d) &&
                     skip_preparation(la,d)!=skip_preparation(ra,d)),
{}

pub proof fn forwarded_entry(origin:nat,first:nat,arm:nat,entry:nat,forwarded:nat)
    requires first<=arm, arm+1_000_000_000nat<=entry, enter(origin,Some(entry)), entry<=forwarded,
    ensures first+1_000_000_000nat<=entry<=forwarded, entry<origin+210_000_000_000nat,
        first<origin+209_000_000_000nat,
{}

// A positive application byte may be delayed after an on-time entry.
pub open spec fn request_possible(origin:nat,lower:nat,stop:nat)->bool {
    lower<origin+209_000_000_000nat && lower+1_000_000_000nat<=stop
}
pub open spec fn byte_path(origin:nat,lower:nat,stop:nat,arm:nat,entry:nat,byte:nat)->bool {
    lower<=arm && arm+1_000_000_000nat<=entry && enter(origin,Some(entry)) && entry<=byte<=stop
}
pub proof fn request_frontier(origin:nat,lower:nat,stop:nat)
    ensures request_possible(origin,lower,stop)==(exists|arm:nat,entry:nat,byte:nat|
        #[trigger] byte_path(origin,lower,stop,arm,entry,byte)),
{
    if request_possible(origin,lower,stop) {
        let t=lower+1_000_000_000nat;
        assert(byte_path(origin,lower,stop,lower,t,t));
    }
}

// The encoded prompt length and payload are private. Only the record width,
// queue counts and actual read progress are used by the public projection.
pub open spec fn input_record(prompt:Seq<u8>)->Seq<u8> {
    Seq::new(65, |i:int| if i==0 {
        if prompt.len()>64 {65u8} else {prompt.len() as u8}
    } else if i<=prompt.len() {prompt[i-1]} else {0u8})
}
// The trusted launcher reads at most 65 raw bytes into the tail of a fresh
// zero-filled buffer. Byte 65 is an overlength probe, never a payload byte.
// The snapshot is identical to framing the full input, including all padding.
pub open spec fn scratch_frame(read:Seq<u8>)->Seq<u8> {
    Seq::new(65, |i:int| if i==0 {read.len() as u8}
        else if i-1<read.len() {read[i-1]} else {0u8})
}
pub proof fn bounded_raw_preload(prompt:Seq<u8>,read:Seq<u8>,sent:int,consumed:int)
    requires read==prompt.take(if prompt.len()>65 {65int} else {prompt.len() as int}),
        0<=consumed<=sent<=65,
    ensures scratch_frame(read)==input_record(prompt),
        scratch_frame(read).subrange(consumed,sent)==input_record(prompt).subrange(consumed,sent),
        scratch_frame(read)[0]<=64 <==> prompt.len()<=64,
{
    assert(scratch_frame(read) =~= input_record(prompt));
    preload_input(prompt,sent,consumed);
}

pub proof fn preload_input(prompt:Seq<u8>, sent:int, consumed:int)
    requires 0<=consumed<=sent<=65,
    ensures ({
        let frame=input_record(prompt);
        &&& frame.len()==65
        &&& frame.subrange(consumed,sent).len()==sent-consumed
        &&& (frame[0]<=64)==(prompt.len()<=64)
        &&& prompt.len()<=64 ==> frame.subrange(1,1+frame[0] as int)==prompt
        &&& forall|i:int| prompt.len()<i<65 ==> #[trigger] frame[i]==0
    }),
{
    let frame=input_record(prompt);
    if prompt.len()<=64 {
        assert(frame.subrange(1,1+frame[0] as int) =~= prompt);
    }
}

pub proof fn preloaded_template(prompt:Seq<u8>)
    requires prompt.len()<=64,
    ensures ({
        let frame=input_record(prompt);
        let from_socket=Seq::<u8>::new(136,|i:int| if 17<=i<81 {frame[i-16]} else {0u8});
        let from_eof=Seq::<u8>::new(136,|i:int| if 17<=i<17+prompt.len() {prompt[i-17]} else {0u8});
        &&& frame[0] as nat==prompt.len()
        &&& from_socket==from_eof
    }),
{
    let frame=input_record(prompt);
    let a=Seq::<u8>::new(136,|i:int| if 17<=i<81 {frame[i-16]} else {0u8});
    let b=Seq::<u8>::new(136,|i:int| if 17<=i<17+prompt.len() {prompt[i-17]} else {0u8});
    assert(a =~= b);
}

// Probability of observing a completed relay request by a public stop.
pub open spec fn rate_error(x:real,y:real)->real {
    if x>=y {x-y} else {y-x}
}
// At an authorized stop the observer can test report availability, and
// any predicate of the returned timestamp when a report is present.
pub open spec fn larger(a:real,b:real)->real {if a>=b {a} else {b}}
pub open spec fn report_gap(p:real,q:real,a:real,b:real)->real {
    larger(rate_error(p,q),larger(rate_error(p*a,q*b),rate_error(p*(1real-a),q*(1real-b))))
}
pub open spec fn report_rate(p:real,a:real,test:spec_fn(Option<bool>)->bool)->real {
    (if test(None) {1real-p} else {0real}) +
    (if test(Some(true)) {p*a} else {0real}) +
    (if test(Some(false)) {p*(1real-a)} else {0real})
}
pub proof fn stopped_report_test(p:real,q:real,a:real,b:real,test:spec_fn(Option<bool>)->bool)
    ensures rate_error(report_rate(p,a,test),report_rate(q,b,test))<=report_gap(p,q,a,b),
{
    assert(p*a+p*(1real-a)==p && q*b+q*(1real-b)==q) by(nonlinear_arith);
    if test(None) {} else {}
    if test(Some(true)) {} else {}
    if test(Some(false)) {} else {}
}
pub proof fn attained_report_test(p:real,q:real,a:real,b:real)->(test:spec_fn(Option<bool>)->bool)
    ensures rate_error(report_rate(p,a,test),report_rate(q,b,test))==report_gap(p,q,a,b),
{
    let g=report_gap(p,q,a,b);
    if g==rate_error(p,q) {
        |o:Option<bool>| o.is_none()
    } else if g==rate_error(p*a,q*b) {
        |o:Option<bool>| o==Some(true)
    } else {
        |o:Option<bool>| o==Some(false)
    }
}
pub proof fn stopped_report_rates(p:real,q:real,a:real,b:real)
    requires 0real<=p<=1real,0real<=q<=1real,0real<=a<=1real,0real<=b<=1real,
    ensures ({
        let d=rate_error(a,b); let g=report_gap(p,q,a,b);
        &&& larger(rate_error(p,q),larger(p,q)*d)<=g
        &&& g<=rate_error(p,q)+(if p<=q {p} else {q})*d
        &&& p==q ==> g==p*d
    }),
{
    if p>=q {
        if a>=b {
            assert(p*(a-b)<=p*a-q*b) by(nonlinear_arith) requires p>=q,b>=0real;
        } else {
            assert(p*(b-a)<=p*(1real-a)-q*(1real-b)) by(nonlinear_arith) requires p>=q,b<=1real;
        }
    } else if b>=a {
        assert(q*(b-a)<=q*b-p*a) by(nonlinear_arith) requires q>=p,a>=0real;
    } else {
        assert(q*(a-b)<=q*(1real-b)-p*(1real-a)) by(nonlinear_arith) requires q>=p,a<=1real;
    }
    let z=rate_error(p,q)+(if p<=q {p} else {q})*rate_error(a,b);
    assert(-z<=p*a-q*b<=z && -z<=p*(1real-a)-q*(1real-b)<=z) by(nonlinear_arith)
        requires 0real<=a<=1real,0real<=b<=1real,0real<=p<=1real,0real<=q<=1real,
        z==(if p>=q {p-q} else {q-p})+(if p<=q {p} else {q})*(if a>=b {a-b} else {b-a});
    assert((if p<=q {p} else {q})*rate_error(a,b)>=0real) by(nonlinear_arith)
        requires p>=0real,q>=0real,rate_error(a,b)>=0real;
}

// At a matched public checkpoint the simulator knows the latched bit.
// Its only choice here is whether the receiver reports that bit or absence.
// a,b are acceptance probabilities for the complete timed continuations
// on presence and absence. ea,eb bound their respective discrepancies.
pub open spec fn checkpoint_mix(p:real,a:real,b:real)->real {
    p*a+(1real-p)*b
}
proof fn distribute_difference(x:real,y:real,z:real)
    ensures x*(y-z)==x*y-x*z, (y-z)*x==y*x-z*x,
{
    assert(x*(y-z)==x*y-x*z && (y-z)*x==y*x-z*x) by(nonlinear_arith);
}

pub proof fn checkpoint_interval(lo:real,hi:real,p:real,a:real,b:real,
    sa:real,sb:real,ea:real,eb:real)
    requires 0real<=lo<=p<=hi<=1real,0real<=sa<=1real,0real<=sb<=1real,
        rate_error(a,sa)<=ea,rate_error(b,sb)<=eb,
    ensures ({
        let m=(lo+hi)/2real;
        rate_error(checkpoint_mix(p,a,b),checkpoint_mix(m,sa,sb))
            <= (hi-lo)/2real+p*ea+(1real-p)*eb
    }),
{
    let m=(lo+hi)/2real;
    let r=(hi-lo)/2real;
    assert(-r<=(p-m)*(sa-sb)<=r) by(nonlinear_arith)
        requires -r<=p-m<=r, -1real<=sa-sb<=1real;
    assert(-(p*ea)<=p*(a-sa)<=p*ea) by(nonlinear_arith)
        requires p>=0real,-ea<=a-sa<=ea;
    assert(-((1real-p)*eb)<=(1real-p)*(b-sb)<=(1real-p)*eb) by(nonlinear_arith)
        requires p<=1real,-eb<=b-sb<=eb;
    distribute_difference(p,a,sa);
    distribute_difference(1real-p,b,sb);
    distribute_difference(p-m,sa,sb);
    distribute_difference(sa,p,m);
    distribute_difference(sb,p,m);
    distribute_difference(sb,1real,p);
    distribute_difference(sb,1real,m);
    assert(checkpoint_mix(p,a,b)-checkpoint_mix(m,sa,sb)
        ==p*(a-sa)+(1real-p)*(b-sb)+(p-m)*(sa-sb));
}

// A test for presence attains the minimax lower bound if both endpoint
// laws are possible at the same simulator-visible history and latch.
pub proof fn checkpoint_endpoints(lo:real,hi:real,q:real)
    requires lo<=hi,
    ensures larger(rate_error(lo,q),rate_error(hi,q))>=(hi-lo)/2real,
{}

pub proof fn stopped_request_rates(high:real,low:real,sim_high:real,sim_low:real,delta:real)
    requires 0real<=low<=high<=1real, 0real<=sim_high<=1real, 0real<=sim_low<=1real,
        0real<=delta, rate_error(sim_high,sim_low)<=delta,
    ensures
        high-low-delta <= rate_error(high,sim_high)+rate_error(low,sim_low),
        high-low-delta <= 2real*rate_error(high,sim_high) ||
        high-low-delta <= 2real*rate_error(low,sim_low),
{}

// Couple the legal histories and random tapes through the same public stop.
// Every candidate uses one decision function in both private-input cases.
pub proof fn request_information<H>(n:nat,left:spec_fn(nat)->H,right:spec_fn(nat)->H,
    decision:spec_fn(H)->bool,high:nat,low:nat)
    requires low<=high<=n,
    ensures ({
        let a=crate::release_jitter::line(0,n,|i:nat| decision(left(i)));
        let b=crate::release_jitter::line(0,n,|i:nat| decision(right(i)));
        let d=crate::release_jitter::line(0,n,|i:nat| left(i)!=right(i));
        &&& high as real-low as real-d as real <= 2real*rate_error(high as real,a as real)
            || high as real-low as real-d as real <= 2real*rate_error(low as real,b as real)
    }),
{
    crate::release_jitter::line_residual(0,n,|i:nat| decision(left(i)),
        |i:nat| decision(right(i)),|i:nat| left(i)!=right(i));
}

// Tight only for this binary observation and the rate constraint. The pair
// of rates need not be realizable by the deployed online simulator.
pub proof fn attainable_request_rates(high:real,low:real,delta:real)
    requires 0real<=low<=high<=1real, delta>=0real,
    ensures ({
        let e=if high-low>delta {(high-low-delta)/2real} else {0real};
        let a=high-e; let b=low+e;
        &&& 0real<=b<=a<=1real && rate_error(a,b)<=delta
        &&& rate_error(high,a)==e && rate_error(low,b)==e
    }),
{}

// Classify only successful type observations of the original fd 0 or 1.
#[derive(PartialEq, Eq)]
pub enum StdioType { Socket, Pipe, Character }
pub open spec fn stdio_kind(input:bool,genuine:bool,aligned:bool)->StdioType {
    if input {
        if aligned || !genuine { StdioType::Socket } else { StdioType::Pipe }
    } else if aligned || genuine { StdioType::Pipe } else { StdioType::Character }
}
pub proof fn stdio_projection<H>(h:H, descriptors:Seq<bool>, genuine:bool, aligned:bool,
    types:Seq<StdioType>, test:spec_fn(H,Seq<StdioType>)->bool)
    requires types.len()==descriptors.len(),
        forall|i:int| 0<=i<types.len() ==> #[trigger] types[i]==stdio_kind(descriptors[i],genuine,aligned),
    ensures
        aligned ==> test(h,types)==test(h,Seq::new(descriptors.len(),|i:int| stdio_kind(descriptors[i],false,true))),
        !aligned && types.len()>0 ==> (types[0]==stdio_kind(descriptors[0],true,false))==genuine,
{
    if aligned {
        assert(types =~= Seq::new(descriptors.len(),|i:int| stdio_kind(descriptors[i],false,true)));
    }
}

// Each row retains all host and private observations in H except the selected
// application-request prefix. Use only a lower bound already known at the stop.
pub struct RequestCut<H> {
    pub history:H,pub origin:nat,pub lower:nat,pub stop:nat,pub prefix:Seq<u8>,
}
pub open spec fn sourced<H>(s:RequestCut<H>)->bool {
    s.prefix.len()>0 ==> exists|a:nat,e:nat,b:nat| #[trigger] byte_path(s.origin,s.lower,s.stop,a,e,b)
}
pub open spec fn remaining_prefix<H>(s:RequestCut<H>)->Option<Seq<u8>> {
    if request_possible(s.origin,s.lower,s.stop) {Some(s.prefix)} else {None}
}
pub proof fn restore_prefix<H>(s:RequestCut<H>)
    requires sourced(s),
    ensures remaining_prefix(s).unwrap_or(seq![])==s.prefix,
{
    request_frontier(s.origin,s.lower,s.stop);
    if s.prefix.len()==0 {assert(s.prefix =~= seq![]);}
}
pub proof fn request_cut_test<H>(l:RequestCut<H>,r:RequestCut<H>,test:spec_fn(H,Seq<u8>)->bool)
    requires sourced(l),sourced(r),l.history==r.history,remaining_prefix(l)==remaining_prefix(r),
    ensures test(l.history,l.prefix)==test(r.history,r.prefix),
{
    restore_prefix(l); restore_prefix(r);
}

// A stopped original history may include clock errors, an unobserved entry,
// or any other raw event in H. Only track a projection if its occurrence
// and the release origin are already available to the public driver.
pub proof fn entry_window(origin:nat,early:nat,late:nat,left:nat,right:nat)
    requires right+early>=left, right<=left+late,
    ensures enter(origin,Some(left))!=enter(origin,Some(right)) ==> ({
        let cut=release_schedule(origin).0;
        left+late>=cut && left<cut+early
    }),
{}

// Exogenous action times and results can depend on full private backend
// state. The ideal path uses only its own initial state, tape and public
// history. Neither the host nor this driver is given private workload state.
pub type Host<O,A>=spec_fn(Seq<O>)->Option<A>;
pub type Driver<P,A,C,K>=spec_fn(P,State,A,C)->(P,Action<K>);
pub type Observe<K,O>=spec_fn(State,Action<K>,State)->O;
pub open spec fn run<P,A,C,K,O>(s:State,p:P,h:Seq<O>,coins:Seq<C>,host:Host<O,A>,
    driver:Driver<P,A,C,K>,obs:Observe<K,O>)->Seq<O> decreases coins.len() {
    if coins.len()==0 || host(h).is_none() {h} else {
        let (next,e)=driver(p,s,host(h).unwrap(),coins[0]);
        let ns=step(s,e.op);
        run(ns,next,h.push(obs(s,e,ns)),coins.skip(1),host,driver,obs)
    }
}

// A matched history induces the same host action. Charge the deployment
// only for differing *observations or queue effects* along the reached
// prefix. Hidden kernel transitions and tape alphabets can be different.
pub open spec fn matched<P,Q,A,C,D,K,O>(s:State,p:P,q:Q,h:Seq<O>,lc:Seq<C>,rc:Seq<D>,host:Host<O,A>,
    physical:Driver<P,A,C,K>,ideal:Driver<Q,A,D,K>,obs:Observe<K,O>)->bool decreases lc.len() {
    if host(h).is_none() {true} else if lc.len()==0 || rc.len()==0 {lc.len()==rc.len()} else {
        let act=host(h).unwrap();
        let (p1,e)=physical(p,s,act,lc[0]);let (q1,f)=ideal(q,s,act,rc[0]);
        let ns=step(s,e.op);let ms=step(s,f.op);
        &&& ns==ms && obs(s,e,ns)==obs(s,f,ms)
        &&& matched(ns,p1,q1,h.push(obs(s,e,ns)),lc.skip(1),rc.skip(1),host,physical,ideal,obs)
    }
}
pub proof fn stopped<P,Q,A,C,D,K,O>(s:State,p:P,q:Q,h:Seq<O>,lc:Seq<C>,rc:Seq<D>,host:Host<O,A>,
    physical:Driver<P,A,C,K>,ideal:Driver<Q,A,D,K>,obs:Observe<K,O>)
    requires matched(s,p,q,h,lc,rc,host,physical,ideal,obs),
    ensures run(s,p,h,lc,host,physical,obs)==run(s,q,h,rc,host,ideal,obs),
    decreases lc.len(),
{
    if host(h).is_some() && lc.len()>0 && rc.len()>0 {
        let a=host(h).unwrap();let (p1,e)=physical(p,s,a,lc[0]);let (q1,f)=ideal(q,s,a,rc[0]);
        let ns=step(s,e.op);
        stopped(ns,p1,q1,h.push(obs(s,e,ns)),lc.skip(1),rc.skip(1),host,physical,ideal,obs);
    }
}
// A deployment refinement can instead be discharged once for every
// reachable physical state. The public state contains queue/scheduler
// information that the ideal driver can initialize and update online.
// Private worker state has no simulator input slot here.
pub open spec fn refines<P,Q,A,C,K>(p:P,s:State,a:A,c:C,project:spec_fn(P)->Q,
    physical:Driver<P,A,C,K>,public:Driver<Q,A,C,K>)->bool {
    let (p1,e)=physical(p,s,a,c);
    let (q1,f)=public(project(p),s,a,c);
    project(p1)==q1 && e==f
}
pub proof fn public_execution<P,Q,A,C,K,O>(s:State,p:P,h:Seq<O>,coins:Seq<C>,host:Host<O,A>,
    project:spec_fn(P)->Q,physical:Driver<P,A,C,K>,public:Driver<Q,A,C,K>,obs:Observe<K,O>,
    valid:spec_fn(P)->bool)
    requires valid(p), forall|p:P,s:State,a:A,c:C| valid(p) ==> (
        #[trigger] refines(p,s,a,c,project,physical,public) && valid(physical(p,s,a,c).0)),
    ensures run(s,p,h,coins,host,physical,obs)==run(s,project(p),h,coins,host,public,obs),
    decreases coins.len(),
{
    if coins.len()>0 && host(h).is_some() {
        let a=host(h).unwrap();let c=coins[0];let (p1,e)=physical(p,s,a,c);
        assert(refines(p,s,a,c,project,physical,public));
        let ns=step(s,e.op);
        public_execution(ns,p1,h.push(obs(s,e,ns)),coins.skip(1),host,project,physical,public,obs,valid);
    }
}

// Coupling rows have the original marginals. Repeated rows implement
// finite rational weights. The test can use its retained context at entry.
pub struct Pair<P,Q,C,D,O> {
    pub left:State,pub right:State,pub p:P,pub q:Q,pub h:Seq<O>,pub lc:Seq<C>,pub rc:Seq<D>,
}
pub open spec fn accepts<P,Q,A,C,D,K,O>(r:Pair<P,Q,C,D,O>,h:Host<O,A>,l:Driver<P,A,C,K>,
    b:Driver<Q,A,D,K>,v:Observe<K,O>,test:spec_fn(Seq<O>)->bool,side:bool)->bool {
    if side {test(run(r.left,r.p,r.h,r.lc,h,l,v))} else {test(run(r.right,r.q,r.h,r.rc,h,b,v))}
}
pub open spec fn charge<P,Q,A,C,D,K,O>(r:Pair<P,Q,C,D,O>,h:Host<O,A>,l:Driver<P,A,C,K>,
    b:Driver<Q,A,D,K>,v:Observe<K,O>)->bool {
    h(r.h).is_some() && (r.lc.len()>0 || r.rc.len()>0) &&
        (r.left!=r.right || !matched(r.left,r.p,r.q,r.h,r.lc,r.rc,h,l,b,v))
}
pub proof fn gap<P,Q,A,C,D,K,O>(n:nat,rows:spec_fn(nat)->Pair<P,Q,C,D,O>,host:Host<O,A>,
    l:Driver<P,A,C,K>,b:Driver<Q,A,D,K>,v:Observe<K,O>,test:spec_fn(Seq<O>)->bool)
    ensures ({
        let yes=|i:nat| accepts(rows(i),host,l,b,v,test,true);
        let no=|i:nat| accepts(rows(i),host,l,b,v,test,false);
        let lost=crate::release_jitter::line(0,n,|i:nat| charge(rows(i),host,l,b,v));
        &&& crate::release_jitter::line(0,n,yes)<=crate::release_jitter::line(0,n,no)+lost
        &&& crate::release_jitter::line(0,n,no)<=crate::release_jitter::line(0,n,yes)+lost
    }),
{
    let yes=|i:nat| accepts(rows(i),host,l,b,v,test,true);
    let no=|i:nat| accepts(rows(i),host,l,b,v,test,false);
    assert forall|i:nat| (#[trigger] yes(i))!=no(i) implies charge(rows(i),host,l,b,v) by {
        let r=rows(i);
        if !charge(r,host,l,b,v) && host(r.h).is_some() && (r.lc.len()>0 || r.rc.len()>0) {
            stopped(r.left,r.p,r.q,r.h,r.lc,r.rc,host,l,b,v);
        }
    }
    crate::release_jitter::line_residual(0,n,yes,no,|i:nat| charge(rows(i),host,l,b,v));
}

}

verus! {
// Recover the observable bytes at any stream cut, including cuts within
// the four-byte length field. Counts and side observations stay visible.
pub open spec fn challenge_view(draw:Seq<u8>,count:nat)->Seq<u8> {
    (seq![0u8,0,0,32]+draw).take(count as int)
}
pub open spec fn visible_challenge(draw:Seq<u8>,count:nat)->Seq<u8> {
    draw.take(if count<4 {0int} else {count as int-4})
}
pub open spec fn restore_challenge(count:nat,visible:Seq<u8>)->Seq<u8> {
    seq![0u8,0,0,32].take(if count<4 {count as int} else {4int})+visible
}
proof fn restore_cut(draw:Seq<u8>,count:nat)
    requires draw.len()==32,count<=36,
    ensures challenge_view(draw,count)==restore_challenge(count,visible_challenge(draw,count)),
{
    let raw=challenge_view(draw,count);let restored=restore_challenge(count,visible_challenge(draw,count));
    assert forall|k:int| 0<=k<count implies #[trigger] raw[k]==restored[k] by {
        if k>=4 {assert(raw[k]==draw[k-4]);assert(restored[k]==draw[k-4]);}
    }
    assert(raw =~= restored);
}
// K carries the rest of the joint observation, including partial-call
// boundaries, returns, timestamps, later events, and addressed deliveries.
pub proof fn challenge_decision<K>(draw:Seq<u8>,count:nat,other:K,test:spec_fn(Seq<u8>,K)->bool)
    requires draw.len()==32,count<=36,
    ensures test(challenge_view(draw,count),other)==test(restore_challenge(count,visible_challenge(draw,count)),other),
{
    restore_cut(draw,count);
}
pub proof fn challenge_cut(left:Seq<u8>,right:Seq<u8>,a:nat,b:nat)
    requires left.len()==32,right.len()==32,a<=36,b<=36,
    ensures (challenge_view(left,a)==challenge_view(right,b)) ==
        (a==b && left.take(if a<4 {0int} else {a as int-4})
            ==right.take(if b<4 {0int} else {b as int-4})),
{
    let x=challenge_view(left,a);let y=challenge_view(right,b);
    let i=if a<4 {0int} else {a as int-4};
    let j=if b<4 {0int} else {b as int-4};
    assert(x.skip(if a<4 {a as int} else {4int}) =~= left.take(i));
    assert(y.skip(if b<4 {b as int} else {4int}) =~= right.take(j));
    restore_cut(left,a);restore_cut(right,b);
}
}

verus! {
// Entries expose their complete supplied buffer, even if the syscall has
// not returned. Return values, times, and interleavings are retained separately.
pub enum ChallengeCall { Enter, Progress(nat), Interrupt, Fail }
pub struct ChallengeWriter {pub used:nat,pub pending:bool,pub closed:bool}
pub open spec fn challenge_remaining(used:nat)->nat {
    if used<4 {(4-used) as nat} else {(36-used) as nat}
}
pub open spec fn challenge_argument(draw:Seq<u8>,used:nat)->Seq<u8> {
    if used<4 {seq![0u8,0,0,32].skip(used as int)} else {draw.skip(used as int-4)}
}
pub open spec fn challenge_enabled(s:ChallengeWriter,e:ChallengeCall)->bool {
    !s.closed && s.used<36 && match e {
        ChallengeCall::Enter=>!s.pending,
        ChallengeCall::Progress(n)=>s.pending && n<=challenge_remaining(s.used),
        _=>s.pending,
    }
}
pub open spec fn challenge_next(s:ChallengeWriter,e:ChallengeCall)->ChallengeWriter {
    match e {
        ChallengeCall::Enter=>ChallengeWriter{pending:true,..s},
        ChallengeCall::Progress(n)=>ChallengeWriter{used:s.used+n,pending:false,closed:n==0 || s.used+n==36},
        ChallengeCall::Interrupt=>ChallengeWriter{pending:false,..s},
        ChallengeCall::Fail=>ChallengeWriter{closed:true,pending:false,..s},
    }
}
pub open spec fn challenge_trace(s:ChallengeWriter,events:Seq<ChallengeCall>)->bool decreases events.len() {
    events.len()==0 || (challenge_enabled(s,events[0]) && challenge_trace(challenge_next(s,events[0]),events.skip(1)))
}
pub open spec fn challenge_arguments(s:ChallengeWriter,events:Seq<ChallengeCall>,draw:Seq<u8>)->Seq<Seq<u8>>
    decreases events.len() {
    if events.len()==0 {seq![]} else {
        let tail=challenge_arguments(challenge_next(s,events[0]),events.skip(1),draw);
        if events[0] is Enter {seq![challenge_argument(draw,s.used)]+tail} else {tail}
    }
}
pub open spec fn entered_body(s:ChallengeWriter,events:Seq<ChallengeCall>)->bool decreases events.len() {
    events.len()>0 && ((events[0] is Enter && s.used>=4) || entered_body(challenge_next(s,events[0]),events.skip(1)))
}
proof fn challenge_suffix(s:ChallengeWriter,events:Seq<ChallengeCall>,a:Seq<u8>,b:Seq<u8>)
    requires challenge_trace(s,events),a.len()==32,b.len()==32,s.used<=4,
        s.used==4 ==> !s.pending,
    ensures (challenge_arguments(s,events,a)==challenge_arguments(s,events,b)) ==
        (!entered_body(s,events) || a==b), decreases events.len(),
{
    if events.len()>0 {
        let e=events[0];let t=challenge_next(s,e);let rest=events.skip(1);
        if e is Enter && s.used==4 {
            assert(challenge_argument(a,4)==a);assert(challenge_argument(b,4)==b);
            assert(challenge_arguments(s,events,a)[0]==a && challenge_arguments(s,events,b)[0]==b);
        } else {
            match e {ChallengeCall::Progress(n)=>{},_=>{}}
            challenge_suffix(t,rest,a,b);
            if e is Enter {
                let x=challenge_arguments(t,rest,a);let y=challenge_arguments(t,rest,b);
                assert(challenge_arguments(s,events,a).skip(1) =~= x);
                assert(challenge_arguments(s,events,b).skip(1) =~= y);
            }
        }
    }
}
pub proof fn stopped_challenge_arguments(events:Seq<ChallengeCall>,a:Seq<u8>,b:Seq<u8>)
    requires a.len()==32,b.len()==32,challenge_trace(ChallengeWriter{used:0,pending:false,closed:false},events),
    ensures ({
        let start=ChallengeWriter{used:0,pending:false,closed:false};
        (challenge_arguments(start,events,a)==challenge_arguments(start,events,b)) ==
            (!entered_body(start,events) || a==b)
    }),
{challenge_suffix(ChallengeWriter{used:0,pending:false,closed:false},events,a,b);}
}

verus! {
pub enum OfferRead { Header(Seq<u8>), Body(nat), Closed }
pub enum ReadOutcome { Bytes(Seq<u8>), Interrupt, Failure }
pub open spec fn offer_demand(s:OfferRead)->nat {
    match s {OfferRead::Header(h)=>(4-h.len()) as nat,OfferRead::Body(n)=>n,OfferRead::Closed=>0}
}
pub open spec fn offer_length(h:Seq<u8>)->nat {
    16777216*(h[0] as nat)+65536*(h[1] as nat)+256*(h[2] as nat)+h[3] as nat
}
// Unsigned comparisons in the two x86 clients after the byte swap.
pub proof fn native_offer_limit(n:u32)
    ensures (n.wrapping_add(0xffffbf4f)>=0xffffbf50)==(0<n<=16560),
{assert((n.wrapping_add(0xffffbf4f)>=0xffffbf50)==(0<n<=16560)) by(bit_vector);}
pub open spec fn offer_after(s:OfferRead,r:ReadOutcome)->OfferRead {
    match r {
        ReadOutcome::Failure=>OfferRead::Closed,
        ReadOutcome::Interrupt=>s,
        ReadOutcome::Bytes(b)=>if b.len()==0 || b.len()>offer_demand(s) {OfferRead::Closed} else {
            match s {
                OfferRead::Header(h)=>{
                    let head=h+b;
                    if head.len()<4 {OfferRead::Header(head)} else {
                        let n=offer_length(head);
                        if 0<n<=16560 {OfferRead::Body(n)} else {OfferRead::Closed}
                    }
                },
                OfferRead::Body(n)=>if b.len()==n {OfferRead::Closed} else {OfferRead::Body((n-b.len()) as nat)},
                OfferRead::Closed=>OfferRead::Closed,
            }
        }
    }
}
// Retain exact returned bytes for the header and lengths for body progress.
// Closing here ends this framing phase; the rest of the application is separate.
pub open spec fn same_offer_return(s:OfferRead,a:ReadOutcome,b:ReadOutcome)->bool {
    match (a,b) {
        (ReadOutcome::Bytes(x),ReadOutcome::Bytes(y))=>x.len()==y.len() && (s is Header ==> x==y),
        (ReadOutcome::Interrupt,ReadOutcome::Interrupt)|(ReadOutcome::Failure,ReadOutcome::Failure)=>true,
        _=>false,
    }
}
pub open spec fn offer_returns_match(s:OfferRead,a:Seq<ReadOutcome>,b:Seq<ReadOutcome>)->bool decreases a.len() {
    a.len()==b.len() && (a.len()==0 || (offer_demand(s)>0 && same_offer_return(s,a[0],b[0]) &&
        offer_returns_match(offer_after(s,a[0]),a.skip(1),b.skip(1))))
}
pub open spec fn offer_demands(s:OfferRead,rs:Seq<ReadOutcome>)->Seq<nat> decreases rs.len() {
    if rs.len()==0 {seq![offer_demand(s)]} else {
        seq![offer_demand(s)]+offer_demands(offer_after(s,rs[0]),rs.skip(1))
    }
}
pub proof fn stopped_offer_demands(s:OfferRead,a:Seq<ReadOutcome>,b:Seq<ReadOutcome>)
    requires offer_returns_match(s,a,b),
    ensures offer_demands(s,a)==offer_demands(s,b), decreases a.len(),
{
    if a.len()>0 {
        match (a[0],b[0]) {(ReadOutcome::Bytes(x),ReadOutcome::Bytes(y))=>{match s {OfferRead::Header(h)=>{},_=>{}}},_=>{}}
        assert(offer_after(s,a[0])==offer_after(s,b[0]));
        stopped_offer_demands(offer_after(s,a[0]),a.skip(1),b.skip(1));
    }
}
}

verus! {
// The native decoder exits on the first mismatching magic byte.
pub enum OfferGate { Size, Magic(nat), EvidenceSize, CopyFields }
pub open spec fn offer_gate(bytes:Seq<u8>)->OfferGate {
    if bytes.len()<176 || bytes.len()>16560 {OfferGate::Size}
    else if bytes[0]!=90 {OfferGate::Magic(0)}
    else if bytes[1]!=84 {OfferGate::Magic(1)}
    else if bytes[2]!=79 {OfferGate::Magic(2)}
    else if bytes[3]!=49 {OfferGate::Magic(3)}
    else {
        let n=confined_boundary::offer::word(bytes,172);
        if 0<n<=16384 && bytes.len()==176+n {OfferGate::CopyFields} else {OfferGate::EvidenceSize}
    }
}
pub proof fn native_offer_sizes(body:u64,evidence:u32)
    ensures (body.wrapping_sub(0x40b1)>0xffffffffffffbffe)==(176<=body<=16560),
        (evidence.wrapping_add(0xffffbfff)>=0xffffc000)==(0<evidence<=16384),
{
    assert((body.wrapping_sub(0x40b1)>0xffffffffffffbffe)==(176<=body<=16560)) by(bit_vector);
    assert((evidence.wrapping_add(0xffffbfff)>=0xffffc000)==(0<evidence<=16384)) by(bit_vector);
}
pub proof fn offer_gate_valid(bytes:Seq<u8>)
    ensures (offer_gate(bytes) is CopyFields)==confined_boundary::offer::valid(bytes),
{}
pub proof fn offer_gate_projection(a:Seq<u8>,b:Seq<u8>)
    requires a.len()==b.len(),176<=a.len()<=16560 ==> (
        a.take(4)==b.take(4) && a.subrange(172,176)==b.subrange(172,176)),
    ensures offer_gate(a)==offer_gate(b),
{
    if 176<=a.len()<=16560 {
        assert forall|i:int| 0<=i<4 implies #[trigger] a[i]==b[i] by {assert(a.take(4)[i]==b.take(4)[i]);}
        assert forall|i:int| 172<=i<176 implies #[trigger] a[i]==b[i] by {
            assert(a.subrange(172,176)[i-172]==b.subrange(172,176)[i-172]);
        }
    }
}
}

verus! {
pub proof fn native_application_limit(n:u32)
    ensures (n.wrapping_sub(1)<0xf000)==(0<n<=61440),
{assert((n.wrapping_sub(1)<0xf000)==(0<n<=61440)) by(bit_vector);}

pub open spec fn first_digest_difference(a:Seq<u8>,b:Seq<u8>,i:nat)->nat decreases 32-i {
    if i>=32 || a[i as int]!=b[i as int] {i} else {first_digest_difference(a,b,i+1)}
}
pub proof fn compared_digest_prefix(a:Seq<u8>,b:Seq<u8>,i:nat)
    requires a.len()==32,b.len()==32,i<=32,
    ensures ({
        let k=first_digest_difference(a,b,i);
        &&& i<=k<=32
        &&& forall|j:int| i<=j<k ==> #[trigger] a[j]==b[j]
        &&& k<32 ==> a[k as int]!=b[k as int]
        &&& (k==32)==(a.skip(i as int)==b.skip(i as int))
    }),decreases 32-i,
{
    if i<32 && a[i as int]==b[i as int] {compared_digest_prefix(a,b,i+1);}
    let k=first_digest_difference(a,b,i);
    if k==32 {assert(a.skip(i as int) =~= b.skip(i as int));}
    else {assert(a.skip(i as int)[k-i]==a[k as int]);assert(b.skip(i as int)[k-i]==b[k as int]);}
}
}

verus! {
// Reconstruct the expected attestation binding directly from public wire slices.
pub open spec fn wire_binding<P:confined_boundary::client::Primitives>(nonce:Seq<u8>,offer:Seq<u8>)->[u8;32] {
    let deployment=P::digest(confined_boundary::preimage::DEPLOYMENT@ + offer.subrange(36,164));
    P::digest(confined_boundary::preimage::BINDING@ + confined_boundary::preimage::NOISE@
        +nonce+offer.subrange(4,36)+deployment@)
}
pub proof fn approved_wire_binding<P:confined_boundary::client::Primitives>(
    policy:confined_boundary::policy::Policy,offer:Seq<u8>,nonce:&[u8;32],
    accepted:confined_boundary::client::Accepted<P::Handshake>,first:Seq<u8>)
    requires confined_boundary::client::accepted::<P>(policy,offer,nonce,accepted,first),
    ensures accepted.approval().claims.binding@==wire_binding::<P>(nonce@,offer)@,
        accepted.approval().binding==wire_binding::<P>(nonce@,offer),
        P::authenticated(offer.skip(176),accepted.approval().claims),
{
    confined_boundary::client::accepted_binding::<P>(policy,offer,nonce,accepted,first);
    let a=accepted.approval();let d=a.deployment@;
    assert(offer.subrange(36,164) =~= d[0]@+d[1]@+d[2]@+d[3]@);
    assert(confined_boundary::preimage::deployment_input(&a.deployment) =~=
        confined_boundary::preimage::DEPLOYMENT@+offer.subrange(36,164));
    assert(offer.skip(176) =~= offer.subrange(176,offer.len() as int));
}
}

verus! {
pub proof fn nitro_wire_binding<A:confined_boundary::nitro_client::Authority,N:confined_boundary::nitro_client::Initiator>(
    policy:confined_boundary::policy::Policy,offer:Seq<u8>,nonce:&[u8;32],
    accepted:confined_boundary::client::Accepted<N::Handshake>,first:Seq<u8>)
    requires confined_boundary::client::accepted::<confined_boundary::nitro_client::Attested<A,N>>(policy,offer,nonce,accepted,first),
    ensures exists|a:A,t:u64,out:confined_boundary::attestation_acceptance::Accepted|
        #[trigger] confined_boundary::attestation_acceptance::authenticated(&a,A::trust_root(),offer.skip(176),t,&out)
        && out.report_data()@==wire_binding::<confined_boundary::nitro_client::Attested<A,N>>(nonce@,offer)@,
{
    approved_wire_binding::<confined_boundary::nitro_client::Attested<A,N>>(policy,offer,nonce,accepted,first);
    let claims=accepted.approval().claims;
    let (a,t,out)=choose|a:A,t:u64,out:confined_boundary::attestation_acceptance::Accepted|
        #[trigger] confined_boundary::attestation_acceptance::authenticated(&a,A::trust_root(),offer.skip(176),t,&out)
        && confined_boundary::nitro_client::maps(&out,claims);
    assert(out.report_data()@==claims.binding@);
}
}

verus! {
// Reuse the original envelope, parsed claims, signatures and pinned chain.
// Only freshness and the certificate validity periods mention the clock.
pub open spec fn clock_window(stamp:u64,ps:Seq<confined_boundary::attestation_path::Profile>,
    leaf:confined_boundary::attestation_path::Profile,t:u64)->bool {
    &&& confined_boundary::attestation_acceptance::fresh(stamp,t)
    &&& confined_boundary::attestation_path::current(leaf,t)
    &&& forall|i:int| 0<=i<ps.len() ==> confined_boundary::attestation_path::current(#[trigger] ps[i],t)
}
// A representative and any second in its cell take the same individual
// time decisions, even when a particular certificate is already expired.
pub proof fn clock_cell_decisions(stamp:u64,a:u64,b:u64,
    ps:Seq<confined_boundary::attestation_path::Profile>)
    requires
        ((a as int) <(u64::MAX as int)/1000+1)==((b as int) <(u64::MAX as int)/1000+1),
        ((a as int) <(stamp as int-30000+999)/1000)==((b as int) <(stamp as int-30000+999)/1000),
        ((a as int) <(stamp as int+300000)/1000+1)==((b as int) <(stamp as int+300000)/1000+1),
        forall|i:int| 0<=i<ps.len() ==> (
            (a<#[trigger] ps[i].not_before)==(b<ps[i].not_before)
            && (a>ps[i].not_after)==(b>ps[i].not_after)),
    ensures confined_boundary::attestation_acceptance::fresh(stamp,a)
            ==confined_boundary::attestation_acceptance::fresh(stamp,b),
        forall|i:int| 0<=i<ps.len() ==> confined_boundary::attestation_path::current(#[trigger] ps[i],a)
            ==confined_boundary::attestation_path::current(ps[i],b),
{}
pub open spec fn signed_clock_fields(bytes:Seq<u8>,stamp:u64,ps:Seq<confined_boundary::attestation_path::Profile>,
    lp:confined_boundary::attestation_path::Profile)->bool {
    exists|e:confined_boundary::attestation_parser::Envelope,v:confined_boundary::attestation_document::ParsedClaims|
        #[trigger] confined_boundary::attestation_parser::original_fields(bytes,e)
        && #[trigger] confined_boundary::attestation_acceptance::parsed(e.payload@,v) && stamp==v.timestamp
        && confined_boundary::attestation_path::certificate_profile(v.certificate@,lp)
        && v.cabundle@.len()==ps.len()
        && forall|i:int| 0<=i<ps.len() ==> confined_boundary::attestation_path::certificate_profile(v.cabundle@[i]@,#[trigger] ps[i])
}
pub proof fn clock_window_between(stamp:u64,ps:Seq<confined_boundary::attestation_path::Profile>,
    lp:confined_boundary::attestation_path::Profile,lo:u64,hi:u64,t:u64)
    requires clock_window(stamp,ps,lp,lo),clock_window(stamp,ps,lp,hi),lo<=t<=hi,
    ensures clock_window(stamp,ps,lp,t),
{}
pub proof fn authenticated_clock_window<P:confined_boundary::attestation_acceptance::Primitives>(
    p:&P,root:Seq<u8>,bytes:Seq<u8>,now:u64,out:&confined_boundary::attestation_acceptance::Accepted)
    requires confined_boundary::attestation_acceptance::authenticated(p,root,bytes,now,out),
    ensures exists|stamp:u64,ps:Seq<confined_boundary::attestation_path::Profile>,lp:confined_boundary::attestation_path::Profile|
        #[trigger] signed_clock_fields(bytes,stamp,ps,lp) && clock_window(stamp,ps,lp,now) && forall|t:u64| clock_window(stamp,ps,lp,t) ==>
            #[trigger] confined_boundary::attestation_acceptance::authenticated(p,root,bytes,t,out),
{
    use confined_boundary::{attestation_acceptance as att,attestation_path as path,attestation_document as doc,attestation_parser as cose};
    let (e,v,key)=choose|e:cose::Envelope,v:doc::ParsedClaims,key:Seq<u8>|
        cose::original_fields(bytes,e) && att::parsed(e.payload@,v) && att::fresh(v.timestamp,now)
        && path::certified(p,root,v.certificate@,v.cabundle@.map(|i:int,b:&[u8]| b@),now,key)
        && confined_boundary::p384_signature::point_encoding(key) && confined_boundary::p384_signature::valid(e.signature@)
        && p.signature_valid(key,P::sha384(doc::signing_bytes(e.protected@,e.payload@)),e.signature@)
        && out.measurement()==P::sha256(att::measurement_bytes(v.pcrs)) && out.report_data()==v.report_data;
    let chain=v.cabundle@.map(|i:int,b:&[u8]| b@);let leaf=v.certificate@;
    let (ps,lp)=choose|ps:Seq<path::Profile>,lp:path::Profile| path::chain_profiles(p,root,chain,now,ps)
        && path::certificate_profile(leaf,lp) && path::current(lp,now) && path::leaf(lp)
        && path::link(p,chain.last(),ps.last(),leaf,lp) && key==path::point_bytes(leaf,lp);
    assert forall|i:int| 0<=i<ps.len() implies path::current(#[trigger] ps[i],now) by {
        assert(path::certificate_profile(chain[i],ps[i]));
    }
    assert forall|i:int| 0<=i<ps.len() implies path::certificate_profile(v.cabundle@[i]@,#[trigger] ps[i]) by {
        assert(path::certificate_profile(chain[i],ps[i]));
    }
    assert(signed_clock_fields(bytes,v.timestamp,ps,lp));
    assert(clock_window(v.timestamp,ps,lp,now));
    assert forall|t:u64| clock_window(v.timestamp,ps,lp,t) implies #[trigger] att::authenticated(p,root,bytes,t,out) by {
        assert(path::chain_profiles(p,root,chain,t,ps));
        assert(path::certified(p,root,leaf,chain,t,key));
    }
}

// m is the monotonic coordinate of the client read, k that of the
// receiver's realtime sample. Offsets need agree only at these two events
// within the calculated margins; intervening clock behavior is unrestricted.
pub proof fn bracket_verification_second(
    challenge:int,first:int,m:int,before:int,after:int,k:int,
    sample:int,client:int,lo:u64,hi:u64)
    requires challenge<=m<=first, before<=k<=after,
        lo as int*1000000000-(sample+challenge-after) <= (client-m)-(sample-k),
        (client-m)-(sample-k) < (hi as int+1)*1000000000-(sample+first-before),
    ensures lo as int <= client/1000000000 <= hi as int,
{}

pub proof fn bracketed_clock_window(stamp:u64,ps:Seq<confined_boundary::attestation_path::Profile>,
    leaf:confined_boundary::attestation_path::Profile,lo:u64,hi:u64,t:u64,
    challenge:int,first:int,m:int,before:int,after:int,k:int,sample:int,client:int)
    requires clock_window(stamp,ps,leaf,lo),clock_window(stamp,ps,leaf,hi),
        challenge<=m<=first,before<=k<=after,t as int==client/1000000000,
        lo as int*1000000000-(sample+challenge-after) <= (client-m)-(sample-k),
        (client-m)-(sample-k) < (hi as int+1)*1000000000-(sample+first-before),
    ensures clock_window(stamp,ps,leaf,t),
{
    bracket_verification_second(challenge,first,m,before,after,k,sample,client,lo,hi);
    clock_window_between(stamp,ps,leaf,lo,hi,t);
}

pub proof fn measured_offset_change(second:u64,client:int,m:int,challenge:int,first:int,
    sample:int,k:int,before:int,after:int)
    requires client/1000000000 == second as int, challenge<=m<=first, before<=k<=after,
    ensures second as int*1000000000-(sample+first-before)
        <= (client-m)-(sample-k)
        <= (second as int+1)*1000000000-1-(sample+challenge-after),
{}

// Unsigned comparisons in the early-cutoff x86-64 verifier. The guard
// precedes the 64-bit multiply; cmovae selects the non-wrapped distance.
pub proof fn native_clock_freshness(second:u64,stamp:u64)
    ensures ({
        let modulus=0x10000000000000000int;
        let ms=(second as int*1000)%modulus;
        let elapsed=(ms-stamp as int)%modulus;
        let advance=(-elapsed)%modulus;
        (stamp!=0 && second<=0x4189374bc6a7ef &&
            (if ms>=stamp {elapsed<0x493e1} else {advance<0x7531}))
            == confined_boundary::attestation_acceptance::fresh(stamp,second)
    }),
{}

// Start at the application's accepted first flight, retaining the same
// attestation output and its binding to the public challenge and offer.
pub proof fn approved_clock_window<A:confined_boundary::nitro_client::Authority,N:confined_boundary::nitro_client::Initiator>(
    policy:confined_boundary::policy::Policy,offer:Seq<u8>,nonce:&[u8;32],
    accepted:confined_boundary::client::Accepted<N::Handshake>,first:Seq<u8>)
    requires confined_boundary::client::accepted::<confined_boundary::nitro_client::Attested<A,N>>(policy,offer,nonce,accepted,first),
    ensures exists|a:A,now:u64,out:confined_boundary::attestation_acceptance::Accepted,
            stamp:u64,ps:Seq<confined_boundary::attestation_path::Profile>,lp:confined_boundary::attestation_path::Profile|
        #[trigger] signed_clock_fields(offer.skip(176),stamp,ps,lp) && clock_window(stamp,ps,lp,now)
        && #[trigger] confined_boundary::attestation_acceptance::authenticated(&a,A::trust_root(),offer.skip(176),now,&out)
        && out.report_data()@==wire_binding::<confined_boundary::nitro_client::Attested<A,N>>(nonce@,offer)@
        && (forall|t:u64| clock_window(stamp,ps,lp,t) ==>
            #[trigger] confined_boundary::attestation_acceptance::authenticated(&a,A::trust_root(),offer.skip(176),t,&out)),
{
    use confined_boundary::{attestation_acceptance as att,nitro_client::Attested};
    nitro_wire_binding::<A,N>(policy,offer,nonce,accepted,first);
    let bytes=offer.skip(176);
    let (a,now,out)=choose|a:A,t:u64,out:att::Accepted|
        #[trigger] att::authenticated(&a,A::trust_root(),bytes,t,&out)
        && out.report_data()@==wire_binding::<Attested<A,N>>(nonce@,offer)@;
    authenticated_clock_window(&a,A::trust_root(),bytes,now,&out);
}
}

use confined_boundary::nitro_client::verify_claims_at;

verus! {
// The checker erases ghost statements and compares this body with the current
// production verify_claims. The observed clock is local to this invocation.
pub fn verify_claims_observed<A:confined_boundary::nitro_client::Authority>(
    a:&A,bytes:&[u8],read:&mut Ghost<Option<u64>>)->(result:Option<confined_boundary::client::Claims>)
    ensures result matches Some(c) ==> final(read)@ is Some &&
        (exists|stamp:u64,ps:Seq<confined_boundary::attestation_path::Profile>,
            leaf:confined_boundary::attestation_path::Profile,out:confined_boundary::attestation_acceptance::Accepted|
            #[trigger] signed_clock_fields(bytes@,stamp,ps,leaf)
            && clock_window(stamp,ps,leaf,final(read)@->Some_0)
            && #[trigger] confined_boundary::attestation_acceptance::authenticated(a,A::trust_root(),bytes@,final(read)@->Some_0,&out)
            && confined_boundary::nitro_client::maps(&out,c)),
{
    proof {*read=Ghost(None);}
    let now=match a.now() {Some(x)=>x,None=>return None};
    proof {*read=Ghost(Some(now));}
    let result=verify_claims_at(a,a.root(),bytes,now);
    proof {
        if result is Some {
            let c=result->Some_0;
            let out=choose|out:confined_boundary::attestation_acceptance::Accepted|
                #[trigger] confined_boundary::attestation_acceptance::authenticated(a,A::trust_root(),bytes@,now,&out)
                && confined_boundary::nitro_client::maps(&out,c);
            authenticated_clock_window(a,A::trust_root(),bytes@,now,&out);
        }
    }
    result
}
}

verus! {
// Partition at the approval decision for a completed offer at the same
// history. Test probabilities include the remaining timed host observations.
pub proof fn approval_cut_overlap(p:real,q:real,fail_l:real,fail_r:real,pass_l:real,pass_r:real,
    fail_cost:real,pass_cost:real)
    requires 0real<=p<=1real,0real<=q<=1real,
        0real<=fail_l<=1real,0real<=fail_r<=1real,0real<=pass_l<=1real,0real<=pass_r<=1real,
        0real<=fail_cost<=1real,0real<=pass_cost<=1real,
        p>0real && q>0real ==> rate_error(fail_l,fail_r)<=fail_cost,
        p<1real && q<1real ==> rate_error(pass_l,pass_r)<=pass_cost,
    ensures rate_error(p*fail_l+(1real-p)*pass_l,q*fail_r+(1real-q)*pass_r)
        <=rate_error(p,q)+crate::read_risk::shared_mass(p,q)*fail_cost
            +crate::read_risk::shared_mass(1real-p,1real-q)*pass_cost,
{
    use crate::read_risk::*;
    let l=|i:nat| if i==0 {p} else {1real-p};
    let r=|i:nat| if i==0 {q} else {1real-q};
    let x=|i:nat| if i==0 {fail_l} else {pass_l};
    let y=|i:nat| if i==0 {fail_r} else {pass_r};
    let e=|i:nat| if i==0 {fail_cost} else {pass_cost};
    startup_overlap(2,l,r,x,y,e);
    reveal_with_fuel(sum,3);
    let f=shared_mass(p,q);
    let s=shared_mass(1real-p,1real-q);
    assert(1real-f-s==rate_error(p,q));
    assert(1real-(f*(1real-fail_cost)+s*(1real-pass_cost))
        ==1real-f-s+f*fail_cost+s*pass_cost) by(nonlinear_arith);
}
}

verus! {
// Only lower bounds on the mass of the publicly forced-rejection class are
// needed. Every host-visible event after entering that class belongs to cost.
pub proof fn forced_rejection_mass(p:real,q:real,left_floor:real,right_floor:real,
    forced_l:real,forced_r:real,other_l:real,other_r:real,cost:real)
    requires 0real<=left_floor<=p<=1real,0real<=right_floor<=q<=1real,0real<=cost<=1real,
        0real<=forced_l<=1real,0real<=forced_r<=1real,0real<=other_l<=1real,0real<=other_r<=1real,
        p>0real && q>0real ==> rate_error(forced_l,forced_r)<=cost,
    ensures rate_error(p*forced_l+(1real-p)*other_l,q*forced_r+(1real-q)*other_r)
        <=1real-crate::read_risk::shared_mass(left_floor,right_floor)*(1real-cost),
{
    use crate::read_risk::shared_mass;
    approval_cut_overlap(p,q,forced_l,forced_r,other_l,other_r,cost,1real);
    let f=shared_mass(p,q);
    let g=shared_mass(left_floor,right_floor);
    assert(g<=f);
    assert(rate_error(p,q)+shared_mass(1real-p,1real-q)==1real-f);
    assert(f*cost-f<=g*cost-g) by(nonlinear_arith)
        requires g<=f,cost<=1real;
    let s=shared_mass(1real-p,1real-q);
    let d=rate_error(p,q);
    assert(d+f*cost+s*1real<=1real-g*(1real-cost)) by(nonlinear_arith)
        requires d+s==1real-f,f*cost-f<=g*cost-g;
    assert(rate_error(p*forced_l+(1real-p)*other_l,q*forced_r+(1real-q)*other_r)<=d+f*cost+s*1real);
}
}

verus! {
// Extremal conditional test probabilities for the information in the mass
// bound. A concrete deployment may impose additional constraints on them.
pub proof fn forced_rejection_sharp(p:real,q:real,cost:real)->(rates:(real,real))
    requires 0real<=p<=1real,0real<=q<=1real,0real<=cost<=1real,
    ensures 0real<=rates.0<=1real,0real<=rates.1<=1real,rate_error(rates.0,rates.1)==cost,
        rate_error(p*rates.0+(1real-p),q*rates.1)
            ==1real-crate::read_risk::shared_mass(p,q)*(1real-cost),
{
    if p<=q {
        assert(p*cost+(1real-p)==1real-p*(1real-cost)) by(nonlinear_arith);
        assert(0real<=p*cost) by(nonlinear_arith) requires 0real<=p,0real<=cost;
        (cost,0real)
    } else {
        assert(0real<=1real-q*(1real-cost)) by(nonlinear_arith)
            requires 0real<=q<=1real,0real<=cost<=1real;
        (1real,1real-cost)
    }
}
}
