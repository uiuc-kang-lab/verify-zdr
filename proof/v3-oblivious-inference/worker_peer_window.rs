//! The original authenticated worker publishes using its live buffers and slot.
use super::*;
#[path="peer_cutoff_window.rs"]
pub mod cutoff;
use check::birth::notification::wait::release::worker as publish;
use vstd::prelude::*;
verus! {
pub proof fn observed<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:raw::Source<M,R,A,T>,
    s:game::State<M,R>,u:game::Request,a:A,coin:(bool,T),before:epoch::Capture,checkpoint:epoch::Capture,
    v:WorkerPrefix,parts:Seq<Segment>,trailer:Seq<u64>,birth:Creation,pre:Trace,post:Trace,r:bool,io:Trace,
    opened:Trace,cleanup:Trace,publication:Trace)
    requires super::super::ordered(reg,before,checkpoint,v,parts,trailer,birth,pre,post,r,io),
        selected(reg,io,birth.child).len()>0,selected(reg,io,birth.child).last()==0xd12351,
        birth::checked(reg,opened,birth.creator,birth.child),
        check::visit_order(|pc|table::sites(true,pc),8169,selected(reg,opened,birth.child)),
        selected(reg,opened,birth.child).len()>0,selected(reg,opened,birth.child).last()==0xa80808,
        publish::response::accepted(reg,cleanup,birth.child,false),
        publish::stage(reg,publication,birth.child,publish::table::worker::pcs()),
        selected(reg,publication,birth.child).len()>0 ==> selected(reg,cleanup,birth.child).len()>0
            && selected(reg,cleanup,birth.child).last()==0xa73119,
        ({
            let obs=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
            src(s,u,a,coin,obs)==before.runs+pre.runs+post.runs+io.runs+opened.runs+cleanup.runs+publication.runs
        }),
    ensures ({
        let c=birth.child;let p=birth.creator;
        let h=selected(reg,cleanup,c).len();let j=selected(reg,publication,c).len();
        let other=auth::outside(reg,before.runs,p,None)+birth::others(reg,pre.runs,p,c)+birth::others(reg,post.runs,p,c)
            +selected(reg,io,p).len()+birth::others(reg,io.runs,p,c)
            +selected(reg,opened,p).len()+birth::others(reg,opened.runs,p,c)
            +auth::outside(reg,cleanup.runs,c,None)+auth::outside(reg,publication.runs,c,None);
        let count=raw::world(z,reg,src)(s,u,a,coin).1.0.0;
        &&& h<=6935 && j<=253
        &&& count==s.0.core.machine.1+12_430_546_986+super::super::super::length(r)+8169+h+j+other
        &&& j==253 ==> count==s.0.core.machine.1+(if r {12_430_566_157nat} else {12_430_566_128nat})+other
    }),
{
    let prior=before.runs+pre.runs+post.runs+io.runs+opened.runs;
    let prefix:raw::Source<M,R,A,T>=|_,_,_,_,_|prior;
    super::observed(z,reg,prefix,s,u,a,coin,before,checkpoint,v,parts,trailer,birth,pre,post,r,io,true,opened);
    raw::observed(z,reg,prefix,s,u,a,coin);
    publish::response::physical(reg,cleanup,birth.child,false);
    publish::table::worker::length();
    publish::charge(reg,publication,birth.child,publish::table::worker::pcs());
    epoch::joined(reg,prior,cleanup.runs,None);
    epoch::joined(reg,prior+cleanup.runs,publication.runs,None);
    raw::observed(z,reg,src,s,u,a,coin);
}
}
