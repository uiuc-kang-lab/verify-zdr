//! CLOCK_MONOTONIC user instructions in the enrolled x86-64 initial-time-namespace vDSO.
//! The mapped timestamp alternative and each observed retry are explicit.
//! One SYSCALL instruction is counted on fallback. Kernel execution is excluded.
use vstd::prelude::*;
verus! {
pub const ENTRY:u64=17;
pub const ODD:u64=7;
pub const TSC:u64=24;
pub const PV:u64=52;
pub const PV_RETRY:u64=24;
pub const USE_DELTA:u64=2;
pub const FINISH:u64=11;
pub const CARRY_SETUP:u64=2;
pub const CARRY:u64=4;
pub const UNSUPPORTED:u64=16;
pub const PV_DISABLED:u64=22;

// check_guest_vdso_clock checks each accepted mapped five-byte read site.
// Four = RDTSC + three one-byte NOPs. Three = RDTSCP + two one-byte NOPs.
// Two covers LFENCE/RDTSC and a read followed by a single alignment NOP.
pub enum ReadSite { Two, Three, Four }
pub struct Sites {pub tsc:ReadSite,pub pv:ReadSite}
pub open spec fn read(site:ReadSite)->nat {
    match site {ReadSite::Two=>2,ReadSite::Three=>3,ReadSite::Four=>4}
}
pub enum Sample { Tsc{delta:bool}, Pv{inner_retries:nat,delta:bool} }
pub enum Retry { Odd, Changed(Sample) }
pub enum SysResult { Ok, Invalid, OtherError }
pub enum Finish {
    Fast{sample:Sample,carry:nat},
    Unsupported{result:SysResult},
    PvDisabled{inner_retries:nat,result:SysResult},
}
pub struct Trace {pub sites:Sites,pub retries:Seq<Retry>,pub finish:Finish}
pub open spec fn pv_retries(s:Sites,r:nat)->nat {r*(PV_RETRY as nat+read(s.pv))}
pub open spec fn sample(s:Sites,x:Sample)->nat {
    match x {
        Sample::Tsc{delta}=>TSC as nat+read(s.tsc)+if delta {USE_DELTA as nat} else {0},
        Sample::Pv{inner_retries,delta}=>PV as nat+read(s.pv)+pv_retries(s,inner_retries)
            +if delta {USE_DELTA as nat} else {0},
    }
}
pub open spec fn retries(s:Sites,r:Seq<Retry>)->nat decreases r.len() {
    if r.len()==0 {0} else {
        retries(s,r.drop_last())+match r.last() {Retry::Odd=>ODD as nat,Retry::Changed(x)=>sample(s,x)}
    }
}
pub open spec fn finish(s:Sites,x:Finish)->nat {
    match x {
        Finish::Fast{sample:x,carry}=>sample(s,x)+FINISH as nat
            +if carry==0 {0} else {CARRY_SETUP as nat+carry*CARRY as nat},
        Finish::Unsupported{..}=>UNSUPPORTED as nat,
        Finish::PvDisabled{inner_retries,..}=>PV_DISABLED as nat+pv_retries(s,inner_retries),
    }
}
pub open spec fn count(t:Trace)->nat {ENTRY as nat+retries(t.sites,t.retries)+finish(t.sites,t.finish)}
// On a response-success worker, a failing vDSO syscall can only be paired
// with a successful musl fallback if its return differs from -EINVAL.
pub open spec fn result(t:Trace)->SysResult {
    match t.finish {Finish::Fast{..}=>SysResult::Ok,Finish::Unsupported{result}|Finish::PvDisabled{result,..}=>result}
}
pub open spec fn success(t:Trace)->bool { result(t) is Ok }
pub proof fn retry(t:Trace,r:Retry)
    ensures count(Trace{retries:t.retries.push(r),..t})==count(t)+match r {
        Retry::Odd=>7nat,Retry::Changed(x)=>sample(t.sites,x),
    },
{
    assert(t.retries.push(r).drop_last() =~= t.retries);
}
pub proof fn ordinary(s:Sites)
    ensures ({
        let t=Trace{sites:s,retries:Seq::empty(),finish:Finish::Fast{sample:Sample::Tsc{delta:true},carry:0}};
        &&& count(t)==54+read(s.tsc)
        &&& count(Trace{finish:Finish::Unsupported{result:SysResult::Ok},..t})==33
        &&& count(Trace{finish:Finish::Fast{sample:Sample::Pv{delta:true,inner_retries:0},carry:1},..t})
            ==88+read(s.pv)
    }),
{
    assert(retries(s,Seq::empty())==0);
    assert(sample(s,Sample::Tsc{delta:true})==26+read(s.tsc));
    assert(pv_retries(s,0)==0);
    assert(sample(s,Sample::Pv{delta:true,inner_retries:0})==54+read(s.pv));
    assert(finish(s,Finish::Fast{sample:Sample::Tsc{delta:true},carry:0})==37+read(s.tsc));
    assert(finish(s,Finish::Fast{sample:Sample::Pv{delta:true,inner_retries:0},carry:1})==71+read(s.pv));
}
}
