//! A host counter sweep can refute a predicted price at a reached cleanup round.
use super::*;
use crate::host_counter_partition::sweeps;
use vstd::prelude::*;
verus! {
pub proof fn sweep_fault<R,L,U,A,K,G>(c:sweeps::Capture,ph:NativeStep<R,U,A,K,G>,ps:PublicStep<L,A,K,G>,
    env:j::Env<Wire<G>,U>,host:j::Host<Wire<G>,A>,r:(R,nat),l:(L,nat),h:j::History<Wire<G>>,t:Seq<K>)
    requires sweeps::valid(c),r.1==l.1,env(h).is_some(),t.len()>0,({
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);
        let n=ps(l.0,a,t[0]).1.retired;let actual=ph(r.0,cmd.0,a,t[0]).1.retired;
        let bounds=sweeps::host_bounds(c);let guest=sweeps::guests(c);
        &&& sweeps::total(c)==Some(actual)
        &&& n<guest+bounds.low || guest+bounds.high<n
    }),
    ensures ({
        let f=first_fault(ph,ps,env,host,r,l,h,t);
        &&& f.is_some() && f.unwrap().round==0 && f.unwrap().cause is Count
        &&& f.unwrap().actual_total==r.1+sweeps::total(c).unwrap()
    }),
{
    sweeps::physical(c.d,c.h,c.terminal,c.runs,c.begin,c.end,c.open,c.close);
    let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);
    assert(ph(r.0,cmd.0,a,t[0]).1.retired!=ps(l.0,a,t[0]).1.retired);
}
}
