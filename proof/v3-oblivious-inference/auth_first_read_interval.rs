//! Authenticated success return through the pending read, its successful 65-byte
//! return, and the preparation CALL. Keep allocator and statx classes explicit.
use super::{amount,authenticated as auth,client_rows,observed,Registry,Capture,Component,Source,model};
use crate::instruction_count_game as game;
#[path="cleanup_cursor.rs"]
pub mod cleanup;
#[path="prepare_release_cut.rs"]
pub mod release;
#[path="auth_record_table.rs"]
pub mod record;
#[path="auth_first_read_table.rs"]
pub mod table;
use vstd::prelude::*;

verus! {

pub struct Class {pub key_match:bool,pub warm_statx:bool}
pub open spec fn length(c:Class)->nat {
    (3520int-if c.key_match {0int} else {33int}-if c.warm_statx {1int} else {0int}) as nat
}
pub open spec fn canonical(c:Class,i:int)->int {
    let n=i+if !c.key_match && i>994 {33int} else {0int};
    n+if c.warm_statx && n>=2877 {1int} else {0int}
}
pub open spec fn position(c:Class,pc:u64)->int {
    let j=table::single(pc);
    j-if !c.key_match && j>994 {33int} else {0int}
        -if c.warm_statx && j>2877 {1int} else {0int}
}
pub open spec fn at(c:Class,n:int,pc:u64)->bool {
    &&& 0<n<=length(c)
    &&& if table::single(pc)>0 {table::single(pc)==canonical(c,n)}
        else {table::repeated(pc).contains(canonical(c,n))}
}
pub open spec fn accepted(reg:Registry,v:Capture,c:Class,begin:nat)->bool {
    let t=v.client.unwrap();let pcs=auth::raw(reg,v);
    &&& v.client.is_some() && reg(t.thread) is Client && client_rows(reg,v.runs,t.thread,t.pcs)
    &&& begin<=length(c)
    &&& forall|j:int| 0<=j<pcs.len() ==> at(c,begin+j+1,#[trigger] pcs[j])
}
pub proof fn stopped(reg:Registry,v:Capture,c:Class,begin:nat,site:u64)
    requires accepted(reg,v,c,begin),auth::raw(reg,v).len()>0,auth::raw(reg,v).last()==site,
        table::single(site)>0,
    ensures ({
        let t=v.client.unwrap().thread;
        let end=position(c,site);
        &&& begin+auth::raw(reg,v).len()==end
        &&& amount(reg,v.runs,None)==end-begin+auth::outside(reg,v.runs,t,None)
        &&& amount(reg,v.runs,Some(Component::Residual))+amount(reg,v.runs,Some(Component::AuthenticatedEntry))
            +auth::additional(reg,v.runs,t)==end-begin+auth::outside(reg,v.runs,t,Some(Component::Residual))
    }),
{
    let t=v.client.unwrap();let pcs=auth::raw(reg,v);
    assert(pcs[pcs.len()-1]==site);
    assert(at(c,begin as int+pcs.len(),site));
    auth::split(reg,v.runs,t.thread,t.pcs);
}
pub proof fn pending(reg:Registry,v:Capture,c:Class)
    requires accepted(reg,v,c,0),auth::raw(reg,v).len()>0,auth::raw(reg,v).last()==0xdb4ec0u64,
    ensures ({
        let t=v.client.unwrap().thread;
        let n=if c.warm_statx {if c.key_match {3519nat} else {3486nat}}
              else {if c.key_match {3520nat} else {3487nat}};
        &&& auth::raw(reg,v).len()==n && length(c)==n
        &&& amount(reg,v.runs,None)==n+auth::outside(reg,v.runs,t,None)
        &&& amount(reg,v.runs,Some(Component::Residual))+amount(reg,v.runs,Some(Component::AuthenticatedEntry))
            +auth::additional(reg,v.runs,t)==n+auth::outside(reg,v.runs,t,Some(Component::Residual))
    }),
{
    table::landmarks();
    stopped(reg,v,c,0,0xdb4ec0u64);
}
// The same native table places the earlier genuine CALL dynamically; the
// longer joined fixture has a different number of free-list comparisons.
pub proof fn dispatch(reg:Registry,v:Capture,c:Class)
    requires accepted(reg,v,c,0),auth::raw(reg,v).len()>0,auth::raw(reg,v).last()==0xa7a02du64,
    ensures auth::raw(reg,v).len()==if c.key_match {1864nat} else {1831nat},
{
    table::landmarks();
    stopped(reg,v,c,0,0xa7a02du64);
}
pub proof fn before_syscall(reg:Registry,v:Capture,c:Class,begin:nat)
    requires accepted(reg,v,c,begin),
    ensures !auth::raw(reg,v).contains(0xdb4ec5u64),
{
    table::landmarks();
    let pcs=auth::raw(reg,v);
    if pcs.contains(0xdb4ec5u64) {
        let j=choose|j:int| 0<=j<pcs.len() && pcs[j]==0xdb4ec5u64;
        assert(at(c,begin+j+1,pcs[j]));
    }
}
pub proof fn physical<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:Source<M,R,A,T>,s:game::State<M,R>,
    u:game::Request,a:A,coin:(bool,T),c:Class)
    requires ({
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
        let v=src(s,u,a,coin,p);
        &&& super::matches_windows(z.profile,reg,v) && accepted(reg,v,c,0)
        &&& auth::raw(reg,v).len()>0 && auth::raw(reg,v).last()==0xdb4ec0u64
    }),
    ensures ({
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
        let v=src(s,u,a,coin,p);
        let x=game::native(model(z,reg,src))(s,u,a,coin);
        x.1.0.0==s.0.core.machine.1+length(c)+auth::outside(reg,v.runs,v.client.unwrap().thread,None)
    }),
{
    let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
    pending(reg,src(s,u,a,coin,p),c);
    observed(z,reg,src,s,u,a,coin);
}

// Continue at the very next ordinal on the same lifetime-qualified client task.
// The native suffix covers read returning 65 and the successful close of its alias.
pub open spec fn record_at(c:Class,n:int,pc:u64)->bool {
    if n<=length(c) {at(c,n,pc)}
    else {n<=length(c)+269 && record::positions(pc).contains(n-length(c))}
}
pub open spec fn record_accepted(reg:Registry,v:Capture,c:Class,begin:nat)->bool {
    let t=v.client.unwrap();let pcs=auth::raw(reg,v);
    &&& v.client.is_some() && reg(t.thread) is Client && client_rows(reg,v.runs,t.thread,t.pcs)
    &&& begin<=length(c)+269
    &&& forall|j:int| 0<=j<pcs.len() ==> record_at(c,begin+j+1,#[trigger] pcs[j])
}
// Captures ending before the read retires reuse the original native predicate.
pub proof fn pre_read_prefix(reg:Registry,v:Capture,c:Class,begin:nat)
    requires begin+auth::raw(reg,v).len()<=length(c),
    ensures record_accepted(reg,v,c,begin)==accepted(reg,v,c,begin),
{
    let pcs=auth::raw(reg,v);
    assert forall|j:int| 0<=j<pcs.len() implies
        (record_at(c,begin+j+1,#[trigger] pcs[j])==at(c,begin+j+1,pcs[j])) by {}
}
pub proof fn record_stop(reg:Registry,v:Capture,c:Class,begin:nat,pc:u64)
    requires record_accepted(reg,v,c,begin),auth::raw(reg,v).len()>0,auth::raw(reg,v).last()==pc,
        pc==0xdb4ec5u64 || pc==0xa794f1u64,
    ensures ({
        let t=v.client.unwrap().thread;
        let end=begin+auth::raw(reg,v).len();
        &&& pc==0xa794f1u64 ==> end==length(c)+269
        &&& pc==0xdb4ec5u64 ==> end==length(c)+1 || end==length(c)+103
        &&& amount(reg,v.runs,None)==end-begin+auth::outside(reg,v.runs,t,None)
        &&& amount(reg,v.runs,Some(Component::Residual))+amount(reg,v.runs,Some(Component::AuthenticatedEntry))
            +auth::additional(reg,v.runs,t)==end-begin+auth::outside(reg,v.runs,t,Some(Component::Residual))
    }),
{
    let t=v.client.unwrap();let pcs=auth::raw(reg,v);
    assert(pcs[pcs.len()-1]==pc);
    assert(record_at(c,begin as int+pcs.len(),pc));
    table::landmarks();record::landmarks();
    auth::split(reg,v.runs,t.thread,t.pcs);
}
pub proof fn prepared(reg:Registry,v:Capture,c:Class)
    requires record_accepted(reg,v,c,0),auth::raw(reg,v).len()>0,auth::raw(reg,v).last()==0xa794f1u64,
    ensures ({
        let t=v.client.unwrap().thread;
        let n=if c.warm_statx {if c.key_match {3788nat} else {3755nat}}
              else {if c.key_match {3789nat} else {3756nat}};
        &&& auth::raw(reg,v).len()==n && n==length(c)+269
        &&& amount(reg,v.runs,None)==n+auth::outside(reg,v.runs,t,None)
        &&& amount(reg,v.runs,Some(Component::Residual))+amount(reg,v.runs,Some(Component::AuthenticatedEntry))
            +auth::additional(reg,v.runs,t)==n+auth::outside(reg,v.runs,t,Some(Component::Residual))
    }),
{
    record_stop(reg,v,c,0,0xa794f1u64);
}
// Both syscalls retire at the same glibc instruction. The native ordinal
// distinguishes the read returning 65 from the later successful close.
pub proof fn syscall_ordinals(reg:Registry,v:Capture,c:Class,begin:nat,j:int)
    requires record_accepted(reg,v,c,begin),0<=j<auth::raw(reg,v).len(),
    ensures (auth::raw(reg,v)[j]==0xdb4ec5u64) <==>
        (begin+j+1==length(c)+1 || begin+j+1==length(c)+103),
{
    let pc=auth::raw(reg,v)[j];let n=begin+j+1;
    assert(record_at(c,n,pc));
    table::landmarks();record::landmarks();
    if n==length(c)+1 || n==length(c)+103 {record::syscall_only(pc);}
}
pub proof fn physical_prepare<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:Source<M,R,A,T>,s:game::State<M,R>,
    u:game::Request,a:A,coin:(bool,T),c:Class)
    requires ({
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
        let v=src(s,u,a,coin,p);
        &&& super::matches_windows(z.profile,reg,v) && record_accepted(reg,v,c,0)
        &&& auth::raw(reg,v).len()>0 && auth::raw(reg,v).last()==0xa794f1u64
    }),
    ensures ({
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
        let v=src(s,u,a,coin,p);
        let x=game::native(model(z,reg,src))(s,u,a,coin);
        x.1.0.0==s.0.core.machine.1+length(c)+269+auth::outside(reg,v.runs,v.client.unwrap().thread,None)
    }),
{
    let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
    prepared(reg,src(s,u,a,coin,p),c);
    observed(z,reg,src,s,u,a,coin);
}
}
