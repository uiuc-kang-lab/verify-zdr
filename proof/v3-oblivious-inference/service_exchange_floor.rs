//! Successful service transport inside the host exchange, independent of model evaluation.
use super::{domain,task,guest_floor as guest,sweeps,Reading,keys};
use crate::{aead_instruction_count as aead,instruction_count_game::callback as cb,
    retired_epoch::{Task,Run},two_guest_retirement as scope};
#[path="generation_residual.rs"]
pub mod residual;
#[path="service_model_floor.rs"]
pub mod model;
#[path="client_service_floor.rs"]
pub mod client;
use vstd::prelude::*;
verus! {
pub const CORE_COPY_MIN:u64=11;
pub const CALLER_DISTANCE:u64=80;
pub const FLOOR:u64=45026;

// Successful record sizes are ten through twenty-six inclusive. The native checker
// takes the minimum of the complete destination-alignment table for each size.
pub open spec fn copy_min(n:int)->nat {
    seq![17nat,20,23,26,29,32,11,14,17,20,23,26,29,32,11,14,17][n-10]
}
proof fn min_copy(n:int) requires 10<=n<=26, ensures CORE_COPY_MIN as nat<=copy_min(n) {
    if n==10 {} else if n==11 {} else if n==12 {} else if n==13 {} else if n==14 {}
    else if n==15 {} else if n==16 {} else if n==17 {} else if n==18 {} else if n==19 {}
    else if n==20 {} else if n==21 {} else if n==22 {} else if n==23 {} else if n==24 {}
    else if n==25 {} else {}
}
pub open spec fn ranked(v:Seq<nat>)->bool {
    &&& v.len()>0 && v[0]==CALLER_DISTANCE as nat && v.last()==1
    &&& forall|k:int| 0<k<v.len() ==> #[trigger] v[k-1]<=v[k]+1
}
proof fn distance(v:Seq<nat>,k:int)
    requires ranked(v),0<=k<v.len(),
    ensures v[0]<=v[k]+k,
    decreases k,
{
    if k>0 {distance(v,k-1);}
}
pub struct Route {
    pub t:Task,pub open_call:int,pub open_entry:int,pub open_ret:int,pub seal_entry:int,pub seal_ret:int,
    pub request_scratch:usize,pub request_dest:usize,pub output:usize,pub n:int,pub copy:nat,
    // Shortest-distance rank at each caller instruction after the open RET, through the send CALL.
    pub ranks:Seq<nat>,
}
pub open spec fn qualified(x:Seq<Run>,service:nat,last:int,q:Route)->bool {
    let unused=|i:nat| 0nat;
    &&& q.t.domain==service && 0<=q.open_call<=q.open_entry<=q.open_ret<=q.seal_entry<=q.seal_ret<=last<=x.len()
    &&& task(q.t,x.subrange(q.open_call,q.open_entry))==1
    &&& task(q.t,x.subrange(q.open_entry,q.open_ret))==
        aead::whole_transport(aead::Machine::Service,aead::Operation::Match,q.request_scratch,q.request_dest,unused)
    &&& ranked(q.ranks) && q.ranks.len()<=task(q.t,x.subrange(q.open_ret,q.seal_entry))
    &&& 10<=q.n<=26 && q.copy>=copy_min(q.n)
    &&& task(q.t,x.subrange(q.seal_entry,q.seal_ret))==
        aead::provider(aead::Machine::Service,aead::Call{packet:aead::Packet::Response,op:aead::Operation::Seal,
            output:q.output,libc:unused})+156+72+3*25+31+q.copy
}
proof fn limbs(x:Seq<Run>,t:Task,i:int,j:int,k:int)
    requires 0<=i<=j<=k<=x.len(),
    ensures task(t,x.subrange(i,k))==task(t,x.subrange(i,j))+task(t,x.subrange(j,k)),
{
    assert(x.subrange(i,k) =~= x.subrange(i,j)+x.subrange(j,k));
    super::exchange::joined(t,x.subrange(i,j),x.subrange(j,k));
}
proof fn included(x:Seq<Run>,t:Task)
    ensures task(t,x)<=domain(t.domain,x),
    decreases x.len(),
{ if x.len()>0 {included(x.drop_last(),t);} }
pub proof fn service(x:Seq<Run>,id:nat,last:int,q:Route)
    requires qualified(x,id,last,q),
    ensures FLOOR as nat<=task(q.t,x),FLOOR as nat<=domain(id,x),
{
    distance(q.ranks,q.ranks.len() as int-1);
    assert(q.ranks[q.ranks.len()-1]==1);
    min_copy(q.n);
    let unused=|i:nat| 0nat;
    aead::transport_bounds(q.request_scratch,q.request_dest,unused);
    let i=(q.output%8) as int;
    if i==0 {} else if i==1 {} else if i==2 {} else if i==3 {}
    else if i==4 {} else if i==5 {} else if i==6 {} else {}
    assert(aead::musl(aead::Packet::Response,q.output)>=127);
    limbs(x,q.t,0,q.open_call,q.open_entry);limbs(x,q.t,0,q.open_entry,q.open_ret);
    limbs(x,q.t,0,q.open_ret,q.seal_entry);limbs(x,q.t,0,q.seal_entry,q.seal_ret);
    limbs(x,q.t,0,q.seal_ret,x.len() as int);assert(x.subrange(0,x.len() as int) =~= x);
    included(x,q.t);
}
pub proof fn physical(d:scope::Domains,h:scope::HostTree,terminal:Seq<Reading>,r:Seq<Run>,
    i:int,j:int,a:sweeps::Samples,b:sweeps::Samples,c:guest::CutOrder,p:Task,ch:Task,
    v:Seq<guest::Iteration>,f:cb::Fixture,q:Route)
    requires 0<=i<=j<=r.len(),scope::separated(d),super::measured(terminal,d,h),
        super::covered(d,h,keys(terminal),r.subrange(i,j)),sweeps::faithful(keys(terminal),r,i,j,a,b),
        guest::qualified(r.subrange(i,j),c,d.recipient,p,ch,v,f),
        qualified(r.subrange(i,j),d.service,c.handler_entry,q),c.selector_sent<=q.open_call,
    ensures scope::physical(d,h,r.subrange(i,j)).is_some(),
        sweeps::sum(keys(terminal),a,b).low+guest::floor(f)+FLOOR as nat
        <=scope::physical(d,h,r.subrange(i,j)).unwrap(),
{
    guest::physical(d,h,terminal,r,i,j,a,b,c,p,ch,v,f);
    service(r.subrange(i,j),d.service,c.handler_entry,q);
}
}
