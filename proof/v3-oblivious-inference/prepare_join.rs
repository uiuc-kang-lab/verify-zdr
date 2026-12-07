//! Scalar genuine invocation. The caller interval ends on its CALL. The
//! second interval begins on the target's first instruction and includes RET.
use super::{checkpoint as worker,amount,authenticated as auth,client_rows,first_read as handoff,included,joined,matches_windows,
    model,observed,Capture,Component,Registry,Run,Source,Task};
use crate::{instruction_count_game as game,prepare_scalar_cost as scalar,sidecar_instruction_count as gate};
#[path="cleanup_grants.rs"]
pub mod grants;
#[path="prepare_scalar_pcs.rs"]
pub mod leaf;
use vstd::prelude::*;
#[path="tokenizer_dispatch_prefix.rs"]
pub mod dispatch;

verus! {

pub type Class=handoff::Class;
pub const ENTRY:u64=0xa8a1b0;
pub const RET:u64=0xa8a824;
pub const CALL:u64=0xa794f1;
pub const BODY:u64=12_430_518_553;

// One physical capture is split at an actual row boundary. Both PC streams
// and both time-ordered run streams must belong to this capture. A task
// includes its domain and birth, so PID/TID reuse cannot join the two halves.
pub open spec fn consecutive(reg:Registry,whole:Capture,head:Capture,body:Capture,c:Class)->bool {
    let h=head.client.unwrap();let b=body.client.unwrap();let w=whole.client.unwrap();
    let p=auth::raw(reg,body);
    &&& whole.client.is_some() && head.client.is_some() && body.client.is_some()
    &&& w.thread==h.thread && b.thread==h.thread
    &&& whole.runs==head.runs+body.runs && w.pcs==h.pcs+b.pcs
    &&& handoff::record_accepted(reg,head,c,0) && auth::raw(reg,head).len()>0 && auth::raw(reg,head).last()==CALL
    &&& client_rows(reg,body.runs,b.thread,b.pcs) && p.len()>0 && p.first()==ENTRY && p.last()==RET
    &&& forall|i:int| 0<=i<p.len() ==> {
        let pc=#[trigger] p[i];
        &&& pc==ENTRY ==> i==0
        &&& pc==RET ==> i+1==p.len()
    }
}

proof fn outside_joined(reg:Registry,a:Seq<Run>,b:Seq<Run>,t:Task)
    ensures auth::outside(reg,a+b,t,None)==auth::outside(reg,a,t,None)+auth::outside(reg,b,t,None),
    decreases b.len(),
{
    if b.len()>0 {
        outside_joined(reg,a,b.drop_last(),t);
        assert((a+b).drop_last() =~= a+b.drop_last());
    } else {assert(a+b =~= a);}
}

pub open spec fn full(c:Class)->nat {
    if c.warm_statx {if c.key_match {12_430_522_341} else {12_430_522_308}}
    else {if c.key_match {12_430_522_342} else {12_430_522_309}}
}
pub proof fn compose(reg:Registry,whole:Capture,head:Capture,body:Capture,c:Class)
    requires consecutive(reg,whole,head,body,c),auth::raw(reg,body).len()==BODY,
    ensures amount(reg,whole.runs,None)==full(c)+auth::outside(reg,whole.runs,whole.client.unwrap().thread,None),
        full(c)==handoff::length(c)+269+BODY,
{
    let t=whole.client.unwrap().thread;
    handoff::prepared(reg,head,c);
    auth::split(reg,body.runs,t,body.client.unwrap().pcs);
    joined(reg,head.runs,body.runs,None);
    outside_joined(reg,head.runs,body.runs,t);
}

// Inherited route: the existing game's window equality counts *all*
// Tokenizer-labelled work. Applying it to this single invocation also
// requires that the label selects exactly this task during this suffix.
pub open spec fn labels(reg:Registry,r:Seq<Run>,t:Task)->bool {
    forall|i:int| 0<=i<r.len() && included(reg,#[trigger] r[i]) ==>
        ((r[i].component is Tokenizer)==(r[i].task==t))
}
proof fn labelled(reg:Registry,r:Seq<Run>,t:Task)
    requires labels(reg,r,t),
    ensures amount(reg,r,None)==auth::outside(reg,r,t,None)+amount(reg,r,Some(Component::Tokenizer)),
    decreases r.len(),
{
    if r.len()>0 {
        let a=r.drop_last();
        assert forall|i:int| 0<=i<a.len() implies #[trigger] a[i]==r[i] by {}
        labelled(reg,a,t);assert(r.last()==r[r.len()-1]);
    }
}
pub proof fn inherited(profile:gate::Profile,reg:Registry,whole:Capture,head:Capture,body:Capture,c:Class)
    requires consecutive(reg,whole,head,body,c),matches_windows(profile,reg,body),
        labels(reg,body.runs,body.client.unwrap().thread),
        body.cut.tokenizer==(game::TokenizerWindow{input:None,libc:|i:nat|scalar::cost(i),begin:0,end:BODY as nat}),
    ensures auth::raw(reg,body).len()==BODY,
        amount(reg,whole.runs,None)==full(c)+auth::outside(reg,whole.runs,whole.client.unwrap().thread,None),
{
    let t=body.client.unwrap().thread;
    scalar::completed();
    labelled(reg,body.runs,t);
    auth::split(reg,body.runs,t,body.client.unwrap().pcs);
    compose(reg,whole,head,body,c);
}

// Finer replay: check the complete *ordered PCs* for every native libc body.
// Work between libc calls is measured on the same task. Its independent
// native certificate gives a total for those non-libc instructions; this
// route still requires that measured subtotal to agree with that certificate.
pub struct Segment {pub application:Seq<u64>,pub libc:Seq<u64>}
pub open spec fn application(p:Seq<u64>)->bool {
    forall|i:int| 0<=i<p.len() ==> !(0xdc6000<=#[trigger] p[i]<0xdc8900)
}
pub open spec fn stream(parts:Seq<Segment>)->Seq<u64> decreases parts.len() {
    if parts.len()==0 {Seq::empty()}
    else {stream(parts.drop_last())+parts.last().application+parts.last().libc}
}
pub open spec fn app_count(parts:Seq<Segment>)->nat decreases parts.len() {
    if parts.len()==0 {0} else {app_count(parts.drop_last())+parts.last().application.len()}
}
pub open spec fn ordered(parts:Seq<Segment>)->bool {
    forall|i:int| 0<=i<parts.len() ==> {
        let x=#[trigger] parts[i];let fee=scalar::cost(i as nat);
        &&& application(x.application)
        &&& leaf::known(fee) && x.libc==leaf::pcs(fee)
    }
}
proof fn accounted(parts:Seq<Segment>)
    requires ordered(parts),
    ensures stream(parts).len()==app_count(parts)+game::tokenizer_libc(|i:nat|scalar::cost(i),parts.len()),
    decreases parts.len(),
{
    if parts.len()>0 {
        let a=parts.drop_last();
        assert forall|i:int| 0<=i<a.len() implies #[trigger] a[i]==parts[i] by {}
        accounted(a);
        assert(parts.last()==parts[parts.len()-1]);
        leaf::extent(scalar::cost((parts.len()-1) as nat));
    }
}

pub open spec fn measured(reg:Registry,body:Capture,parts:Seq<Segment>,trailer:Seq<u64>)->bool {
    &&& parts.len()==800 && ordered(parts) && application(trailer)
    &&& auth::raw(reg,body)==stream(parts)+trailer
    &&& app_count(parts)+trailer.len()==game::TOKENIZER_NONLIBC as nat
}
pub proof fn replayed(reg:Registry,whole:Capture,head:Capture,body:Capture,c:Class,parts:Seq<Segment>,trailer:Seq<u64>)
    requires consecutive(reg,whole,head,body,c),measured(reg,body,parts,trailer),
    ensures auth::raw(reg,body).len()==BODY,
        amount(reg,whole.runs,None)==full(c)+auth::outside(reg,whole.runs,whole.client.unwrap().thread,None),
{
    accounted(parts);scalar::completed();
    compose(reg,whole,head,body,c);
}

// Only the final link to the existing observation API needs matches_windows
// for the *whole* capture. No component counts from those windows are used
// to establish the measured same-task subtotal in replayed().
pub proof fn physical<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:Source<M,R,A,T>,s:game::State<M,R>,
    u:game::Request,a:A,coin:(bool,T),head:Capture,body:Capture,c:Class,parts:Seq<Segment>,trailer:Seq<u64>)
    requires ({
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
        let whole=src(s,u,a,coin,p);
        &&& matches_windows(z.profile,reg,whole) && consecutive(reg,whole,head,body,c) && measured(reg,body,parts,trailer)
    }),
    ensures ({
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
        let whole=src(s,u,a,coin,p);
        let x=game::native(model(z,reg,src))(s,u,a,coin);
        x.1.0.0==s.0.core.machine.1+full(c)+auth::outside(reg,whole.runs,whole.client.unwrap().thread,None)
    }),
{
    let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
    replayed(reg,src(s,u,a,coin,p),head,body,c,parts,trailer);
    observed(z,reg,src,s,u,a,coin);
}


// The cleanup rows start with the native return address. Both concatenations
// preserve the domain, thread birth, and global order of all enrolled work.
pub open spec fn adjacent(reg:Registry,whole:Capture,prepared:Capture,cleanup:Capture,entry:u64)->bool {
    let w=whole.client.unwrap();
    let p=prepared.client.unwrap();
    let q=cleanup.client.unwrap();
    let raw=auth::raw(reg,cleanup);
    &&& whole.client.is_some() && prepared.client.is_some() && cleanup.client.is_some()
    &&& reg(w.thread) is Client && w.thread==p.thread && w.thread==q.thread
    &&& whole.runs==prepared.runs+cleanup.runs && w.pcs==p.pcs+q.pcs
    &&& client_rows(reg,cleanup.runs,q.thread,q.pcs)
    &&& raw.len()>0 ==> raw.first()==entry
}

pub open spec fn continued(reg:Registry,whole:Capture,prepared:Capture,cleanup:Capture)->bool {
    adjacent(reg,whole,prepared,cleanup,0xa794f7)
}

pub proof fn extended(reg:Registry,whole:Capture,prepared:Capture,cleanup:Capture,c:Class,n:nat)
    requires continued(reg,whole,prepared,cleanup),
        amount(reg,prepared.runs,None)==full(c)+auth::outside(reg,prepared.runs,prepared.client.unwrap().thread,None),
        amount(reg,cleanup.runs,None)==n+auth::outside(reg,cleanup.runs,cleanup.client.unwrap().thread,None),
    ensures amount(reg,whole.runs,None)==full(c)+n+auth::outside(reg,whole.runs,whole.client.unwrap().thread,None),
{
    joined(reg,prepared.runs,cleanup.runs,None);
    outside_joined(reg,prepared.runs,cleanup.runs,whole.client.unwrap().thread);
}

pub proof fn sleep_observation<M,R,A,T>(
    z:game::Model<M,R,A,T>,reg:Registry,src:Source<M,R,A,T>,s:game::State<M,R>,
    u:game::Request,a:A,coin:(bool,T),head:Capture,body:Capture,prepared:Capture,cleanup:Capture,
    c:Class,parts:Seq<Segment>,trailer:Seq<u64>,k:nat,returned:bool)
    requires ({
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
        let whole=src(s,u,a,coin,p);
        &&& matches_windows(z.profile,reg,whole) && continued(reg,whole,prepared,cleanup)
        &&& consecutive(reg,prepared,head,body,c) && measured(reg,body,parts,trailer)
        &&& auth::raw(reg,cleanup)==handoff::release::schedule(k,returned)
    }),
    ensures ({
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
        let whole=src(s,u,a,coin,p);
        let x=game::native(model(z,reg,src))(s,u,a,coin);
        x.1.0.0==s.0.core.machine.1+full(c)+(if returned {879int} else {864int})+32*k
            +auth::outside(reg,whole.runs,whole.client.unwrap().thread,None)
    }),
{
    let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
    let whole=src(s,u,a,coin,p);
    replayed(reg,prepared,head,body,c,parts,trailer);
    handoff::release::physical(reg,cleanup,k,returned);
    extended(reg,whole,prepared,cleanup,c,(if returned {879nat} else {864nat})+32*k);
    observed(z,reg,src,s,u,a,coin);
}

// An architectural sample at any allowed interruption in the three wipes
// replaces the fixed sleep offset. At the prepare return itself the cleanup
// task may have zero rows while another enrolled task has already run.
pub proof fn cleanup_observation<M,R,A,T>(
    z:game::Model<M,R,A,T>,reg:Registry,src:Source<M,R,A,T>,s:game::State<M,R>,
    u:game::Request,a:A,coin:(bool,T),head:Capture,body:Capture,prepared:Capture,cleanup:Capture,
    c:Class,parts:Seq<Segment>,trailer:Seq<u64>,first:handoff::cleanup::Sample,last:handoff::cleanup::Sample)
    requires ({
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
        let whole=src(s,u,a,coin,p);
        &&& matches_windows(z.profile,reg,whole) && continued(reg,whole,prepared,cleanup)
        &&& consecutive(reg,prepared,head,body,c) && measured(reg,body,parts,trailer)
        &&& handoff::cleanup::capture(reg,cleanup,handoff::cleanup::Point::Setup(0),first,last)
    }),
    ensures ({
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
        let whole=src(s,u,a,coin,p);
        let x=game::native(model(z,reg,src))(s,u,a,coin);
        x.1.0.0==s.0.core.machine.1+full(c)+handoff::cleanup::offset(last)
            +auth::outside(reg,whole.runs,whole.client.unwrap().thread,None)
    }),
{
    let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
    let whole=src(s,u,a,coin,p);
    let start=handoff::cleanup::Point::Setup(0);
    replayed(reg,prepared,head,body,c,parts,trailer);
    handoff::cleanup::decoded(start,first);
    handoff::cleanup::ledger(start,auth::raw(reg,cleanup),last);
    handoff::cleanup::physical(reg,cleanup,start,first,last);
    extended(reg,whole,prepared,cleanup,c,auth::raw(reg,cleanup).len());
    observed(z,reg,src,s,u,a,coin);
}

// Coherent warm-statx checkpoint witness from the continuous native replay.
// The successfully returned wait has no interruptions in this witness.
pub struct WorkerPrefix {
    pub head:Capture,pub body:Capture,pub prepared:Capture,
    pub release:Capture,pub through_release:Capture,pub worker:Capture,
}
pub open spec fn worker_prefix(reg:Registry,whole:Capture,v:WorkerPrefix,c:Class,w:worker::Class,
    parts:Seq<Segment>,trailer:Seq<u64>)->bool {
    &&& c.warm_statx && c.key_match==w.key_match
    &&& consecutive(reg,v.prepared,v.head,v.body,c) && measured(reg,v.body,parts,trailer)
    &&& continued(reg,v.through_release,v.prepared,v.release)
    &&& auth::raw(reg,v.release)==handoff::release::schedule(0,true)
    &&& adjacent(reg,whole,v.through_release,v.worker,0xa79577)
    &&& worker::accepted(reg,v.worker,w)
}

pub proof fn worker_amount(reg:Registry,whole:Capture,v:WorkerPrefix,c:Class,w:worker::Class,
    parts:Seq<Segment>,trailer:Seq<u64>)
    requires worker_prefix(reg,whole,v,c,w,parts,trailer),
    ensures amount(reg,whole.runs,None)==full(c)+879+worker::progress(reg,v.worker,w)
        +auth::outside(reg,whole.runs,whole.client.unwrap().thread,None),
        auth::raw(reg,v.worker).len()>0 && auth::raw(reg,v.worker).last()==worker::terminal(w)
            ==> worker::progress(reg,v.worker,w)==worker::length(w),
{
    replayed(reg,v.prepared,v.head,v.body,c,parts,trailer);
    handoff::release::physical(reg,v.release,0,true);
    extended(reg,v.through_release,v.prepared,v.release,c,879);
    worker::physical(reg,v.worker,w);
    if auth::raw(reg,v.worker).len()>0 && auth::raw(reg,v.worker).last()==worker::terminal(w) {
        worker::complete(reg,v.worker,w);
    }
    joined(reg,v.through_release.runs,v.worker.runs,None);
    outside_joined(reg,v.through_release.runs,v.worker.runs,whole.client.unwrap().thread);
}

pub proof fn worker_observation<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:Source<M,R,A,T>,
    s:game::State<M,R>,u:game::Request,a:A,coin:(bool,T),v:WorkerPrefix,c:Class,w:worker::Class,
    parts:Seq<Segment>,trailer:Seq<u64>)
    requires ({
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
        worker_prefix(reg,src(s,u,a,coin,p),v,c,w,parts,trailer)
    }),
    ensures ({
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
        let whole=src(s,u,a,coin,p);
        let runs=|ss,uu,aa,cc,p|src(ss,uu,aa,cc,p).runs;
        let x=crate::retirement_calendar::raw::world(z,reg,runs)(s,u,a,coin);
        x.1.0.0==s.0.core.machine.1+full(c)+879+worker::progress(reg,v.worker,w)
            +auth::outside(reg,whole.runs,whole.client.unwrap().thread,None)
    }),
{
    let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
    worker_amount(reg,src(s,u,a,coin,p),v,c,w,parts,trailer);
    crate::retirement_calendar::raw::observed(z,reg,|ss,uu,aa,cc,p|src(ss,uu,aa,cc,p).runs,s,u,a,coin);
}

pub open spec fn to_pthread(w:worker::Class)->nat {
    if w.lookup {if w.key_match {5892} else {5878}} else {worker::length(w)}
}
// before is contiguous through the CALL entering pthread_create. A fresh
// loader includes its actual lookup suffix on the parent task.
pub open spec fn at_birth(reg:Registry,before:Capture,checkpoint:Capture,v:WorkerPrefix,c:Class,
    w:worker::Class,lookup:Option<Capture>,parts:Seq<Segment>,trailer:Seq<u64>)->bool {
    &&& worker_prefix(reg,checkpoint,v,c,w,parts,trailer)
    &&& auth::raw(reg,v.worker).len()>0 && auth::raw(reg,v.worker).last()==worker::terminal(w)
    &&& lookup.is_some()==w.lookup
    &&& if w.lookup {
        let x=lookup.unwrap();let r=auth::raw(reg,x);
        &&& adjacent(reg,before,checkpoint,x,0xdb32f0)
        &&& worker::fresh::accepted(reg,x) && r.len()>0 && r.last()==worker::fresh::LAST
    } else {before==checkpoint && !w.key_match}
}

pub proof fn pthread_amount(reg:Registry,before:Capture,checkpoint:Capture,v:WorkerPrefix,c:Class,
    w:worker::Class,lookup:Option<Capture>,parts:Seq<Segment>,trailer:Seq<u64>)
    requires at_birth(reg,before,checkpoint,v,c,w,lookup,parts,trailer),
    ensures amount(reg,before.runs,None)==full(c)+879+to_pthread(w)
        +auth::outside(reg,before.runs,before.client.unwrap().thread,None),
{
    worker_amount(reg,checkpoint,v,c,w,parts,trailer);
    if w.lookup {
        let x=lookup.unwrap();
        worker::fresh::physical(reg,x);
        worker::fresh::table::landmarks();
        joined(reg,checkpoint.runs,x.runs,None);
        outside_joined(reg,checkpoint.runs,x.runs,before.client.unwrap().thread);
    }
}

pub proof fn birth_observation<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,
    src:crate::retirement_calendar::raw::Source<M,R,A,T>,s:game::State<M,R>,u:game::Request,a:A,
    coin:(bool,T),before:Capture,checkpoint:Capture,v:WorkerPrefix,c:Class,w:worker::Class,
    lookup:Option<Capture>,parts:Seq<Segment>,trailer:Seq<u64>,pre:worker::birth::Trace,
    post:worker::birth::Trace,child:Task,birth:worker::birth::Creation)
    requires at_birth(reg,before,checkpoint,v,c,w,lookup,parts,trailer),
        worker::birth::supported(reg,pre,post,before.client.unwrap().thread,child,birth),
        forall|i:int| 0<=i<before.runs.len() ==> (#[trigger] before.runs[i]).task!=child,
        ({
            let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
            src(s,u,a,coin,p)==before.runs+(pre.runs+post.runs)
        }),
    ensures ({
        let parent=before.client.unwrap().thread;
        let x=crate::retirement_calendar::raw::world(z,reg,src)(s,u,a,coin);
        let n=worker::birth::selected(reg,post,parent).len();let m=worker::birth::selected(reg,post,child).len();
        &&& n<=34 && m<=6
        &&& x.1.0.0==s.0.core.machine.1+full(c)+879+to_pthread(w)+1002+n+m
            +auth::outside(reg,before.runs,parent,None)+worker::birth::others(reg,pre.runs,parent,child)
            +worker::birth::others(reg,post.runs,parent,child)
    }),
{
    pthread_amount(reg,before,checkpoint,v,c,w,lookup,parts,trailer);
    worker::birth::fork_amount(reg,pre,post,before.client.unwrap().thread,child,birth);
    joined(reg,before.runs,pre.runs+post.runs,None);
    crate::retirement_calendar::raw::observed(z,reg,src,s,u,a,coin);
}

}
