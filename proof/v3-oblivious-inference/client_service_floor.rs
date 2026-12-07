//! Concurrent physical floors for the genuine client, recipient callback and service.
use super::super::{guest_floor as guest,sweeps,keys,task,domain,Reading};
use super::{model,Route,FLOOR};
use crate::{instruction_count_game as game,retirement_calendar::raw,retired_epoch::{self as ep,prepare,checkpoint as ck,Task,Run},
    service_supervisor as slot,two_guest_retirement as scope,sidecar_instruction_count as gate};
use ep::{authenticated as auth,first_read as first};
use ck::birth::{self,selected,Creation,Trace,altstack::transport as tx,notification::wait::release::worker as publication};
use vstd::prelude::*;
#[path="client_receipt_floor.rs"]
pub mod receipt;
verus! {
pub struct Client {
    pub before:ep::Capture,pub checkpoint:ep::Capture,pub v:prepare::WorkerPrefix,pub parts:Seq<prepare::Segment>,
    pub trailer:Seq<u64>,pub birth:Creation,pub pre:Trace,pub post:Trace,pub rseq:bool,pub io:Trace,
    pub open:Trace,pub cleanup:Trace,pub published:Trace,
}
pub open spec fn local(c:Client)->ep::Registry {
    |t:Task|if t==c.birth.creator || t==c.birth.child {ep::Role::Client} else {ep::Role::External}
}
pub open spec fn prefix(c:Client)->Seq<Run> {
    c.before.runs+c.pre.runs+c.post.runs+c.io.runs+c.open.runs+c.cleanup.runs+c.published.runs
}
pub open spec fn charge(c:Client)->nat {
    if c.rseq {12_430_566_157nat} else {12_430_566_128nat}
}
pub open spec fn published(c:Client)->bool {
    let reg=local(c);let b=c.birth;let child=b.child;
    &&& tx::ordered(reg,c.before,c.checkpoint,c.v,c.parts,c.trailer,b,c.pre,c.post,c.rseq,c.io)
    &&& selected(reg,c.io,child).len()>0 && selected(reg,c.io,child).last()==0xd12351
    &&& birth::checked(reg,c.open,b.creator,child)
    &&& ck::visit_order(|pc|tx::open::table::sites(true,pc),8169,selected(reg,c.open,child))
    &&& selected(reg,c.open,child).len()>0 && selected(reg,c.open,child).last()==0xa80808
    &&& publication::response::accepted(reg,c.cleanup,child,false)
    &&& selected(reg,c.cleanup,child).len()>0 && selected(reg,c.cleanup,child).last()==0xa73119
    &&& publication::stage(reg,c.published,child,publication::table::worker::pcs())
    &&& selected(reg,c.published,child).len()==253
}
proof fn client<M,R,A,T>(z:game::Model<M,R,A,T>,s:game::State<M,R>,u:game::Request,a:A,
    coin:(bool,T),c:Client)
    requires published(c),
    ensures charge(c)<=ep::amount(local(c),prefix(c),None),
{
    let reg=local(c);
    let src:raw::Source<M,R,A,T>=|_,_,_,_,_|prefix(c);
    tx::open::peer::observed(z,reg,src,s,u,a,coin,c.before,c.checkpoint,c.v,c.parts,c.trailer,c.birth,c.pre,
        c.post,c.rseq,c.io,c.open,c.cleanup,c.published);
    raw::observed(z,reg,src,s,u,a,coin);
}
// Keep all four lifetime identities. A single process can execute in parallel
// with its worker, the origin and the authenticated recipient handler.
proof fn separate(c:Client,r:Seq<Run>,id:nat,p:Task,h:Task)
    requires c.birth.creator.domain==id,c.birth.child.domain==id,p.domain==id,h.domain==id,
        p!=h && p!=c.birth.creator && p!=c.birth.child && h!=c.birth.creator && h!=c.birth.child,
    ensures ep::amount(local(c),r,None)+task(p,r)+task(h,r)<=domain(id,r),
    decreases r.len(),
{
    if r.len()>0 {separate(c,r.drop_last(),id,p,h);}
}
// Any prefix already retired at the host opening cut is deducted explicitly.
pub open spec fn inside(c:Client,prior:Seq<Run>)->nat {
    let earlier=ep::amount(local(c),prior,None);
    if earlier<charge(c) {(charge(c)-earlier) as nat} else {0nat}
}
proof fn unborn(c:Client,r:Seq<Run>)
    requires forall|i:int| 0<=i<r.len() ==> (#[trigger] r[i]).task!=c.birth.child,
    ensures auth::outside(local(c),r,c.birth.creator,None)==0,
    decreases r.len(),
{
    if r.len()>0 {
        let pre=r.drop_last();
        assert forall|i:int| 0<=i<pre.len() implies #[trigger] pre[i]==r[i] by {}
        unborn(c,pre);
        assert(r.last()==r[r.len()-1]);
    }
}
// The opening observation may find the original thread waiting on its first
// private input. Account for either placement of the syscall retirement.
pub proof fn input_cut(c:Client,v:ep::Capture)
    requires v.client.is_some(),v.client.unwrap().thread==c.birth.creator,
        forall|i:int| 0<=i<v.runs.len() ==> (#[trigger] v.runs[i]).task!=c.birth.child,
        ({
            let reg=local(c);let k=first::Class{warm_statx:true,key_match:false};let p=auth::raw(reg,v);
            first::accepted(reg,v,k,0) || (first::record_accepted(reg,v,k,0) && p.len()>0
                && p.last()==0xdb4ec5 && forall|i:int| 0<=i<p.len()-1 ==> #[trigger] p[i]!=0xdb4ec5)
        }),
    ensures ep::amount(local(c),v.runs,None)<=3487,inside(c,v.runs)>=charge(c)-3487,
{
    let reg=local(c);let k=first::Class{warm_statx:true,key_match:false};let p=auth::raw(reg,v);
    let i=p.len() as int-1;
    if first::accepted(reg,v,k,0) {
        if p.len()>0 {assert(first::at(k,i+1,p[i]));}
    } else {
        assert(p[i]==p.last());
        first::syscall_ordinals(reg,v,k,0,i);
        if p.len()>3487 { first::syscall_ordinals(reg,v,k,0,3486);assert(p[3486]!=0xdb4ec5); }
    }
    unborn(c,v.runs);
    auth::split(reg,v.runs,c.birth.creator,v.client.unwrap().pcs);
}
proof fn clip(c:Client,x:Seq<Run>,prior:Seq<Run>,lo:int,hi:int)
    requires 0<=lo<=hi<=x.len(),raw::records(prefix(c))==raw::records(prior+x.subrange(lo,hi)),
        charge(c)<=ep::amount(local(c),prefix(c),None),
    ensures inside(c,prior)<=ep::amount(local(c),x,None),
{
    let middle=x.subrange(lo,hi);
    raw::erasing_labels(local(c),prefix(c));
    raw::erasing_labels(local(c),prior+middle);
    assert(ep::amount(local(c),prefix(c),None)==ep::amount(local(c),prior+middle,None));
    ep::joined(local(c),prior,middle,None);
    let a=ep::amount(local(c),prior,None);
    let b=ep::amount(local(c),middle,None);
    assert(charge(c)<=a+b);
    assert(inside(c,prior)<=b);
    assert(x =~= x.take(lo)+middle+x.skip(hi));
    ep::joined(local(c),x.take(lo),middle,None);
    ep::joined(local(c),x.take(lo)+middle,x.skip(hi),None);
    assert(ep::amount(local(c),x,None)==ep::amount(local(c),x.take(lo),None)+b+ep::amount(local(c),x.skip(hi),None));
}
pub proof fn physical<M,R,A,T>(z:game::Model<M,R,A,T>,s:game::State<M,R>,u:game::Request,a:A,coin:(bool,T),
    d:scope::Domains,h:scope::HostTree,terminal:Seq<Reading>,r:Seq<Run>,i:int,j:int,
    early:sweeps::Samples,late:sweeps::Samples,order:guest::CutOrder,p:Task,handler:Task,
    rows:Seq<guest::Iteration>,f:game::callback::Fixture,q:Route,reg:ep::Registry,cap:ep::Capture,
    state:slot::State,body:Option<Seq<u8>>,c:Client,prior:Seq<Run>,lo:int,hi:int)
    requires 0<=i<=j<=r.len(),scope::separated(d),super::super::measured(terminal,d,h),
        super::super::covered(d,h,keys(terminal),r.subrange(i,j)),sweeps::faithful(keys(terminal),r,i,j,early,late),
        guest::qualified(r.subrange(i,j),order,d.recipient,p,handler,rows,f),
        super::qualified(r.subrange(i,j),d.service,order.handler_entry,q),order.selector_sent<=q.open_call,
        cap.runs==r.subrange(i,j),body matches Some(b) && b!=slot::sentinel() ==>
            model::sampled(z.profile,reg,cap,q.t,state,body.unwrap()),
        published(c),c.birth.creator.domain==d.recipient,c.birth.child.domain==d.recipient,
        p!=c.birth.creator && p!=c.birth.child && handler!=c.birth.creator && handler!=c.birth.child,
        0<=lo<=hi<=cap.runs.len(),raw::records(prefix(c))==raw::records(prior+cap.runs.subrange(lo,hi)),
    ensures scope::physical(d,h,cap.runs).is_some(),
        sweeps::sum(keys(terminal),early,late).low+guest::floor(f)+FLOOR as nat+inside(c,prior)
            +(if body matches Some(b) && b!=slot::sentinel() {model::GENERATE as nat+model::INSTALL as nat} else {0nat})
        <=scope::physical(d,h,cap.runs).unwrap(),
{
    hide(published);
    hide(model::sampled);
    hide(prefix);
    hide(inside);
    let x=cap.runs;
    client(z,s,u,a,coin,c);
    clip(c,x,prior,lo,hi);
    assert(q.t.domain==d.service);
    assert(p.domain==d.recipient && handler.domain==d.recipient && p!=handler);
    separate(c,x,d.recipient,p,handler);
    guest::recipient(x,order,d.recipient,p,handler,rows,f);
    if body.is_some() && body.unwrap()!=slot::sentinel() {
        model::measured(z.profile,reg,cap,q,order.handler_entry,state,body.unwrap());
    } else {super::service(x,d.service,order.handler_entry,q);}
    sweeps::physical(d,h,terminal,r,i,j,early,late);
}
}
