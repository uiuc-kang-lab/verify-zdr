//! An already published worker, its original creator and the later notification task.
use super::*;
use check::birth::notification::{self,wait::release};
#[path="peer_cutoff_table.rs"]
pub mod paths;
use vstd::prelude::*;
verus! {
pub struct Tail {pub create:Trace,pub child:Trace,pub latch:Trace,pub wait:Trace,pub sent:Trace}
pub open spec fn runs(x:Tail)->Seq<epoch::Run> {
    x.create.runs+x.child.runs+x.latch.runs+x.wait.runs+x.sent.runs
}
pub open spec fn residual(reg:Registry,x:Tail,p:epoch::Task,n:epoch::Task)->nat {
    auth::outside(reg,x.create.runs,p,None)+auth::outside(reg,x.child.runs,n,None)
    +auth::outside(reg,x.latch.runs,p,None)+auth::outside(reg,x.wait.runs,n,None)
    +auth::outside(reg,x.sent.runs,n,None)
}
pub open spec fn fee(reg:Registry,x:Tail,p:epoch::Task,n:epoch::Task)->nat {
    selected(reg,x.create,p).len()+selected(reg,x.child,n).len()+selected(reg,x.latch,p).len()
    +selected(reg,x.wait,n).len()+selected(reg,x.sent,n).len()
}
pub open spec fn accepted(reg:Registry,x:Tail,p:epoch::Task,n:epoch::Task,k:release::Kernel)->bool {
    &&& publish::stage(reg,x.create,p,paths::creator::pcs())
    &&& publish::stage(reg,x.child,n,paths::trampoline::pcs())
    &&& publish::stage(reg,x.latch,p,paths::latch::pcs())
    &&& publish::stage(reg,x.wait,n,paths::notification::pcs())
    &&& release::readout(reg,x.sent,n,true,k)
    &&& selected(reg,x.child,n).len()>0 ==> selected(reg,x.create,p)==paths::creator::pcs()
    &&& selected(reg,x.latch,p).len()>0 ==> selected(reg,x.child,n)==paths::trampoline::pcs()
    &&& selected(reg,x.wait,n).len()>0 ==> selected(reg,x.latch,p)==paths::latch::pcs()
    &&& k.timer is Some ==> selected(reg,x.wait,n)==paths::notification::pcs()
}
pub proof fn physical(reg:Registry,x:Tail,p:epoch::Task,n:epoch::Task,k:release::Kernel)
    requires accepted(reg,x,p,n,k),
    ensures epoch::amount(reg,runs(x),None)==fee(reg,x,p,n)+residual(reg,x,p,n),
        fee(reg,x,p,n)<=8608,
        k.send is Some ==> fee(reg,x,p,n)>=8517 && k.send==Some(1),
        selected(reg,x.sent,n).len()==204 ==> fee(reg,x,p,n)==8608 && k.close==Some(0),
{
    paths::creator::length();paths::trampoline::length();paths::latch::length();paths::notification::length();
    publish::charge(reg,x.create,p,paths::creator::pcs());publish::charge(reg,x.child,n,paths::trampoline::pcs());
    publish::charge(reg,x.latch,p,paths::latch::pcs());publish::charge(reg,x.wait,n,paths::notification::pcs());
    release::tail_amount(reg,x.sent,n,true,k);
    epoch::joined(reg,x.create.runs,x.child.runs,None);
    epoch::joined(reg,x.create.runs+x.child.runs,x.latch.runs,None);
    epoch::joined(reg,x.create.runs+x.child.runs+x.latch.runs,x.wait.runs,None);
    epoch::joined(reg,x.create.runs+x.child.runs+x.latch.runs+x.wait.runs,x.sent.runs,None);
}
pub proof fn observed<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:raw::Source<M,R,A,T>,
    s:game::State<M,R>,u:game::Request,a:A,coin:(bool,T),before:epoch::Capture,checkpoint:epoch::Capture,
    v:WorkerPrefix,parts:Seq<Segment>,trailer:Seq<u64>,birth:Creation,pre:Trace,post:Trace,io:Trace,
    opened:Trace,cleanup:Trace,publication:Trace,second:Creation,x:Tail,k:release::Kernel)
    requires super::super::super::ordered(reg,before,checkpoint,v,parts,trailer,birth,pre,post,true,io),
        selected(reg,io,birth.child).len()>0,selected(reg,io,birth.child).last()==0xd12351,
        birth::checked(reg,opened,birth.creator,birth.child),
        check::visit_order(|pc|table::sites(true,pc),8169,selected(reg,opened,birth.child)),
        selected(reg,opened,birth.child).len()>0,selected(reg,opened,birth.child).last()==0xa80808,
        publish::response::accepted(reg,cleanup,birth.child,false),
        selected(reg,cleanup,birth.child).len()>0,selected(reg,cleanup,birth.child).last()==0xa73119,
        publish::stage(reg,publication,birth.child,publish::table::worker::pcs()),
        selected(reg,publication,birth.child)==publish::table::worker::pcs(),
        notification::distinct(birth,second,reg),accepted(reg,x,birth.creator,second.child,k),
        ({
            let prior=before.runs+pre.runs+post.runs+io.runs+opened.runs+cleanup.runs+publication.runs;
            let obs=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
            &&& notification::absent(prior+x.create.runs,second.child)
            &&& src(s,u,a,coin,obs)==prior+runs(x)
        }),
    ensures ({
        let c=birth.child;let p=birth.creator;let n=second.child;
        let other=auth::outside(reg,before.runs,p,None)+birth::others(reg,pre.runs,p,c)+birth::others(reg,post.runs,p,c)
            +selected(reg,io,p).len()+birth::others(reg,io.runs,p,c)
            +selected(reg,opened,p).len()+birth::others(reg,opened.runs,p,c)
            +auth::outside(reg,cleanup.runs,c,None)+auth::outside(reg,publication.runs,c,None)
            +residual(reg,x,p,n);
        let count=raw::world(z,reg,src)(s,u,a,coin).1.0.0;
        &&& count==s.0.core.machine.1+12_430_566_157nat+fee(reg,x,p,n)+other
        &&& selected(reg,x.sent,n).len()==204 ==> count==s.0.core.machine.1+12_430_574_765nat+other
    }),
{
    let prior=before.runs+pre.runs+post.runs+io.runs+opened.runs+cleanup.runs+publication.runs;
    let prefix:raw::Source<M,R,A,T>=|_,_,_,_,_|prior;
    publish::table::worker::length();
    super::observed(z,reg,prefix,s,u,a,coin,before,checkpoint,v,parts,trailer,birth,pre,post,true,io,opened,cleanup,publication);
    raw::observed(z,reg,prefix,s,u,a,coin);
    physical(reg,x,birth.creator,second.child,k);
    epoch::joined(reg,prior,runs(x),None);
    raw::observed(z,reg,src,s,u,a,coin);
}
}
