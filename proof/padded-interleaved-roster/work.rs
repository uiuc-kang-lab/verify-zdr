//! Meter the scheduler invocations needed to reconstruct the challenge's two packet choices.
use vstd::prelude::*;
use crate::{machine::*,tester};
use roster::{duplex::Frame,stopped::History};
verus! {
pub open spec fn remaining<S>(c:Cut<S>)->nat {
    match c {Cut::End(_)=>0,Cut::Send(_,_,_,n)=>n}
}
// Count every reached choice, including a decision to halt or an intercepted command.
pub open spec fn choices<S>(x:Outside,h:History,open:bool,z:Driver<S>,s:State<S>,fuel:nat)->nat decreases fuel {
    if fuel==0 {0} else {
        1+match (z.choose)(s.local) {
            None=>0nat,Some(cmd)=>if intercept(x,z,s,cmd) {0nat} else {
                choices(x,h,open,z,step(insert(x,public(h,open)),z,s,cmd),(fuel-1) as nat)
            }
        }
    }
}
pub proof fn budget<S>(x:Outside,h:History,open:bool,z:Driver<S>,s:State<S>,fuel:nat)
    ensures choices(x,h,open,z,s,fuel)+remaining(seek(x,h,open,z,s,fuel))<=fuel,
    decreases fuel,
{
    if fuel>0 {
        if let Some(cmd)=(z.choose)(s.local) {
            if !intercept(x,z,s,cmd) {
                budget(x,h,open,z,step(insert(x,public(h,open)),z,s,cmd),(fuel-1) as nat);
            }
        }
    }
}
pub open spec fn continuation<S>(x:Outside,h:History,open:bool,z:Driver<S>,c:Cut<S>,frame:Frame)->nat {
    match c {Cut::End(_)=>0,Cut::Send(s,d,_,n)=>choices(x,h,open,z,publish(z,s,x.focus,d,frame),n)}
}
pub proof fn suffix<S>(x:Outside,h:History,open:bool,z:Driver<S>,c:Cut<S>,frame:Frame)
    ensures continuation(x,h,open,z,c,frame)+remaining(tester::after(x,z,h,open,c,frame))<=remaining(c),
{
    if let Cut::Send(s,d,_,n)=c {budget(x,h,open,z,publish(z,s,x.focus,d,frame),n);}
}
pub proof fn path<S>(x:Outside,h:History,open:bool,z:Driver<S>,s:S,fuel:nat,request:Frame,response:Frame)
    ensures ({
        let start=initial(s,x.other.len()+1);let first=tester::before(x,z,s,fuel,h,open);
        let second=tester::after(x,z,h,open,first,request);
        let until_request=choices(x,h,open,z,start,fuel);
        let until_response=continuation(x,h,open,z,first,request);
        let until_vote=continuation(x,h,open,z,second,response);
        &&& until_request+until_response+until_vote<=fuel
        &&& (until_request+until_response)+(until_request+until_response+until_vote)<=2*fuel
    }),
{
    let start=initial(s,x.other.len()+1);let first=tester::before(x,z,s,fuel,h,open);
    budget(x,h,open,z,start,fuel);suffix(x,h,open,z,first,request);
    suffix(x,h,open,z,tester::after(x,z,h,open,first,request),response);
}
}
