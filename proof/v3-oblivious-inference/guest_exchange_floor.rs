//! Evidence-qualified guest work between the two host birth-sweep cuts.
use super::{domain,keys,task,sweeps,Reading};
use crate::{instruction_count_game::callback as cb,retired_epoch::{Run,Task},two_guest_retirement as scope};
#[path="private_origin_floor.rs"]
pub mod private;
use vstd::prelude::*;

verus! {
pub const WIPE_INIT:u64=1;
pub const WIPE_ITER:u64=8;
pub const WIPE_STRIDE:u64=5;
pub const WIPE_BYTES:u64=4480;
pub const ADMITTED:u64=34999;
pub const REFUSED:u64=35002;
pub struct CutOrder {
    // Relative boundaries within the post-proxy-birth to post-teardown-birth interval.
    pub selector_sent:int,pub handler_entry:int,pub handler_return:int,
    pub send_success:int,pub wipe_entry:int,pub wipe_init_done:int,pub wipe_return:int,
    pub zero_exit_wait:int,pub quote:int,pub control_eof:int,
}
pub open spec fn ordered(c:CutOrder,n:nat)->bool {
    0<=c.selector_sent<=c.handler_entry<=c.handler_return<=c.send_success<=c.wipe_entry
    <=c.wipe_init_done<=c.wipe_return<=c.zero_exit_wait<=c.quote<=c.control_eof<=n
}
// These are native ABI witnesses, not guest telemetry fields in the signed receipt.
// Each row is an observed/justified iteration boundary on the same parent task.
pub struct Iteration {pub end:int,pub bytes:nat}
pub open spec fn at(c:CutOrder,v:Seq<Iteration>,k:int)->int {
    if k==0 {c.wipe_init_done} else {v[k-1].end}
}
pub open spec fn bytes(v:Seq<Iteration>,k:int)->nat {
    if k==0 {0} else {v[k-1].bytes}
}
pub open spec fn wipe(x:Seq<Run>,c:CutOrder,p:Task,v:Seq<Iteration>)->bool {
    &&& task(p,x.subrange(c.wipe_entry,c.wipe_init_done))==WIPE_INIT as nat
    &&& at(c,v,v.len() as int)==c.wipe_return && bytes(v,v.len() as int)==WIPE_BYTES as nat
    &&& forall|k:int| 0<=k<v.len() ==> {
        let row=#[trigger] v[k];
        &&& c.wipe_init_done<=at(c,v,k)<=row.end<=c.wipe_return
        &&& row.bytes==bytes(v,k)+WIPE_STRIDE as nat
        &&& task(p,x.subrange(at(c,v,k),row.end))==WIPE_ITER as nat
    }
}
proof fn split(x:Seq<Run>,t:Task,i:int,j:int,k:int)
    requires 0<=i<=j<=k<=x.len(),
    ensures task(t,x.subrange(i,k))==task(t,x.subrange(i,j))+task(t,x.subrange(j,k)),
{
    assert(x.subrange(i,k) =~= x.subrange(i,j)+x.subrange(j,k));
    super::exchange::joined(t,x.subrange(i,j),x.subrange(j,k));
}
proof fn counted(x:Seq<Run>,c:CutOrder,p:Task,v:Seq<Iteration>,k:int)
    requires ordered(c,x.len()),wipe(x,c,p,v),0<=k<=v.len(),
    ensures bytes(v,k)==5*k,
        c.wipe_init_done<=at(c,v,k)<=c.wipe_return,
        task(p,x.subrange(c.wipe_entry,at(c,v,k)))==1+8*k,
    decreases k,
{
    if k>0 {
        counted(x,c,p,v,k-1);
        let row=v[k-1];
        assert(row.bytes==bytes(v,k-1)+5);
        split(x,p,c.wipe_entry,at(c,v,k-1),row.end);
    }
}
proof fn within(x:Seq<Run>,t:Task,a:int,b:int)
    requires 0<=a<=b<=x.len(),
    ensures task(t,x.subrange(a,b))<=task(t,x),
{
    split(x,t,0,a,b);split(x,t,0,b,x.len() as int);
    assert(x.subrange(0,x.len() as int) =~= x);
}
proof fn two(id:nat,p:Task,ch:Task,x:Seq<Run>)
    requires p!=ch,p.domain==id,ch.domain==id,
    ensures task(p,x)+task(ch,x)<=domain(id,x),
    decreases x.len(),
{
    if x.len()>0 {two(id,p,ch,x.drop_last());}
}
pub open spec fn floor(f:cb::Fixture)->nat {
    match f {cb::Fixture::Arithmetic=>ADMITTED as nat,cb::Fixture::Overlength=>REFUSED as nat}
}
// Signed success gives semantic gates. Relating those gates to the physical
// cut and these native windows requires faithful execution of the enrolled ABI.
pub open spec fn qualified(x:Seq<Run>,c:CutOrder,id:nat,p:Task,ch:Task,v:Seq<Iteration>,f:cb::Fixture)->bool {
    &&& ordered(c,x.len()) && p!=ch && p.domain==id && ch.domain==id
    &&& task(ch,x.subrange(c.handler_entry,c.handler_return))==
        cb::cost(Some(cb::Window{fixture:f,begin:0,end:cb::total(f)}))
    &&& wipe(x,c,p,v)
}
pub proof fn recipient(x:Seq<Run>,c:CutOrder,id:nat,p:Task,ch:Task,v:Seq<Iteration>,f:cb::Fixture)
    requires qualified(x,c,id,p,ch,v,f),
    ensures floor(f)<=task(p,x)+task(ch,x),floor(f)<=domain(id,x),
{
    counted(x,c,p,v,v.len() as int);
    assert(v.len()==896);
    within(x,p,c.wipe_entry,c.wipe_return);
    within(x,ch,c.handler_entry,c.handler_return);
    two(id,p,ch,x);
    cb::complete(f,cb::total(f));
    match f {cb::Fixture::Arithmetic=>{},cb::Fixture::Overlength=>{}}
}
pub proof fn physical(d:scope::Domains,h:scope::HostTree,terminal:Seq<Reading>,r:Seq<Run>,
    i:int,j:int,a:sweeps::Samples,b:sweeps::Samples,c:CutOrder,p:Task,ch:Task,v:Seq<Iteration>,f:cb::Fixture)
    requires 0<=i<=j<=r.len(),scope::separated(d),super::measured(terminal,d,h),
        super::covered(d,h,keys(terminal),r.subrange(i,j)),sweeps::faithful(keys(terminal),r,i,j,a,b),
        qualified(r.subrange(i,j),c,d.recipient,p,ch,v,f),
    ensures scope::physical(d,h,r.subrange(i,j)).is_some(),
        sweeps::sum(keys(terminal),a,b).low + domain(d.service,r.subrange(i,j)) + floor(f)
            <=scope::physical(d,h,r.subrange(i,j)).unwrap(),
{
    sweeps::physical(d,h,terminal,r,i,j,a,b);
    recipient(r.subrange(i,j),c,d.recipient,p,ch,v,f);
}
}
