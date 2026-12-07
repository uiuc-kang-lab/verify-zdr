//! Successful, uninterrupted waits in the service-bound origin and pinned glibc.
//! The clock-provider trace counts guest vDSO instructions through return.
use crate::guest_vdso_count as vdso;
use vstd::prelude::*;
verus! {
pub const CONSTRUCTOR:u64 = 23;
pub const WRAPPER:u64 = 16;
pub const READABLE:u64 = 64;
pub const OPEN_SYSCALL:u64 = 11;
pub const PPOLL:u64 = 22;
pub const WAITPID:u64 = 11;
pub const WAITID:u64 = 10;
pub const SINGLE:u64 = 19;
pub const DISABLED:u64 = 21;
pub const EXITING:u64 = 23;
pub const ENABLED:u64 = 50;
pub const VDSO_DISPATCH:u64 = 11;
pub const CLOCK_SYSCALL:u64 = 10;
pub const CHILD_WAIT:u64 = 24;
pub const FRESH_WAITPID:u64 = 39;
pub const FRESH_PIDFD:u64 = 37;
pub const NORMAL_EXIT:u64 = 57;

pub enum Cancel { Single, Disabled, Exiting, Enabled }
pub open spec fn cancel(c:Cancel)->nat {
    match c { Cancel::Single=>SINGLE as nat, Cancel::Disabled=>DISABLED as nat,
        Cancel::Exiting=>EXITING as nat, Cancel::Enabled=>ENABLED as nat }
}
pub enum Reap { Pid, Descriptor }
pub open spec fn reap(r:Reap)->nat {
    match r { Reap::Pid=>FRESH_WAITPID as nat+WAITPID as nat,
        Reap::Descriptor=>FRESH_PIDFD as nat+NORMAL_EXIT as nat+WAITID as nat }
}
pub enum Clock { Syscall, Guest(vdso::Trace) }
pub open spec fn clock(c:Clock)->nat {
    match c { Clock::Syscall=>CLOCK_SYSCALL as nat, Clock::Guest(t)=>VDSO_DISPATCH as nat+vdso::count(t) }
}
pub open spec fn work(r:Reap, poll_state:Cancel, reap_state:Cancel, c:Clock, zero_time:bool)->nat {
    CONSTRUCTOR as nat+WRAPPER as nat+READABLE as nat+(if zero_time {1nat} else {0nat})
        +OPEN_SYSCALL as nat+PPOLL as nat+CHILD_WAIT as nat+reap(r)
        +cancel(poll_state)+cancel(reap_state)+clock(c)
}
pub proof fn ordinary(r:Reap,t:vdso::Trace)
    ensures work(r,Cancel::Enabled,Cancel::Enabled,Clock::Guest(t),false)
        == (match r { Reap::Pid=>321nat, Reap::Descriptor=>375nat }) + vdso::count(t),
        work(r,Cancel::Enabled,Cancel::Enabled,Clock::Syscall,false)
        == (match r { Reap::Pid=>320nat, Reap::Descriptor=>374nat }),
{}
pub proof fn stable_timestamp(r:Reap,s:vdso::Sites)
    ensures ({
        let clock=Clock::Guest(vdso::Trace{sites:s,retries:Seq::empty(),
            finish:vdso::Finish::Fast{sample:vdso::Sample::Tsc{delta:true},carry:0}});
        work(r,Cancel::Enabled,Cancel::Enabled,clock,false)
            ==(match r {Reap::Pid=>375nat,Reap::Descriptor=>429nat})+vdso::read(s.tsc)
    }),
{
    vdso::ordinary(s);
    ordinary(r,vdso::Trace{sites:s,retries:Seq::empty(),
            finish:vdso::Finish::Fast{sample:vdso::Sample::Tsc{delta:true},carry:0}});
}
}
