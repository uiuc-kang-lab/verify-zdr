//! Submit the actual source-selected query online against the same signing ledger.
use vstd::prelude::*;
use crate::{binding_experiment::{self as ex,Trial},binding_game::{self as game,Replay,Call},
    binding_monitor::{self as mon,Archive,Query},composition::Transport,effects::Hash,
    finite_oracle::{self as dist,Choice},nitro_client::{Authority,Initiator},online_oracle::{self as protocol,Algorithms,Keys,Limits,State,Op,Bytes},
    transcript::{History,Schedule}};
verus! {
pub struct Directory {pub checks:Seq<(Bytes,nat)>,pub comparisons:nat}
pub open spec fn handles(f:Algorithms,s:State)->Directory {
    Directory {checks:s.slots.map(|i:int,x:protocol::Slot| ((f.pk)(x.secret),x.checks)),comparisons:s.pairs}
}
pub open spec fn available(b:Limits,dir:Directory,q:Query)->Option<nat> {
    match q {
        Query::Verify(r)=>{
            if exists|i:int| 0<=i<dir.checks.len() && dir.checks[i].0==r.leaf && dir.checks[i].1<b.verifies {
                Some((choose|i:int| 0<=i<dir.checks.len() && dir.checks[i].0==r.leaf && dir.checks[i].1<b.verifies) as nat)
            }else{None}
        },
        Query::Compare(_,_)=>if dir.comparisons<b.comparisons {Some(0)}else{None},
    }
}
pub open spec fn slot(f:Algorithms,b:Limits,s:State,q:Query)->Option<nat> {available(b,handles(f,s),q)}
pub open spec fn dispatch(b:Limits,dir:Directory,q:Query)->Option<Op> {
    match available(b,dir,q) {None=>None,Some(i)=>Some(match q {
        Query::Verify(r)=>Op::Check(i,r.input,r.signature),Query::Compare(x,y)=>Op::Compare(x,y),
    })}
}
pub open spec fn request(f:Algorithms,b:Limits,s:State,q:Query)->Option<Op> {
    dispatch(b,handles(f,s),q)
}
pub open spec fn primitive_match<A:Authority,N:Initiator>(f:Algorithms,k:Keys,q:Query)->bool {
    match q {
        Query::Verify(r)=>forall|a:A| #[trigger] a.signature_valid(r.leaf,A::sha384(r.input),r.signature)
            ==> protocol::curve(f,k)(r.leaf,r.input,r.signature),
        Query::Compare(x,y)=>protocol::hash(f,k)(x)@==N::digest(x)@ && protocol::hash(f,k)(y)@==N::digest(y)@,
    }
}
pub open spec fn send(f:Algorithms,k:Keys,b:Limits,s:State,q:Query)->State {
    match request(f,b,s,q) {None=>s,Some(op)=>dist::advance(protocol::action(f,k,b,s,op),Seq::empty(),Seq::empty())}
}
pub proof fn submitted<A:Authority,N:Initiator>(f:Algorithms,k:Keys,b:Limits,s:State,q:Query)
    requires protocol::legal(f,b,s),request(f,b,s,q) is Some,primitive_match::<A,N>(f,k,q),
    ensures ({
        let next=send(f,k,b,s,q);let verify=protocol::curve(f,k);let hash=protocol::hash(f,k);
        &&& next.calls==s.calls.push(Call::Submit(q)) && protocol::legal(f,b,next)
        &&& game::submitted::<A,N>(protocol::archive(s),next.calls,q,verify,hash)
        &&& mon::wins::<A,N>(protocol::archive(s),q) ==> game::lost(next.calls,verify,hash)
    }),
{
    let i=slot(f,b,s,q).unwrap();let op=request(f,b,s,q).unwrap();let next=send(f,k,b,s,q);
    protocol::preserves(f,k,b,s,op,Seq::empty(),Seq::empty());
    match q {
        Query::Verify(r)=>{assert(handles(f,s).checks[i as int].0==(f.pk)(s.slots[i as int].secret));assert(i<s.slots.len() && (f.pk)(s.slots[i as int].secret)==r.leaf && s.slots[i as int].checks<b.verifies);},
        Query::Compare(_,_)=>{assert(s.pairs<b.comparisons);},
    }
    assert(next.calls==s.calls.push(Call::Submit(q)));
    let n=s.calls.len() as int;
    assert(next.calls.take(n) =~= s.calls);assert(next.calls[n]==Call::Submit(q));
    let verify=protocol::curve(f,k);let hash=protocol::hash(f,k);let a=protocol::archive(s);
    if let Query::Verify(r)=q {assert(protocol::log_ok(s,r));}
    assert(game::same::<A,N>(a,game::before(next.calls,n),q,verify,hash));
    assert(game::submitted::<A,N>(a,next.calls,q,verify,hash));
    if mon::wins::<A,N>(a,q) {game::transfer::<A,N>(a,next.calls,q,verify,hash);}
}
/// The retained state is the signing-oracle prefix at the time the audited
/// attempt is inspected. A matching archive is supplied by the shared log.
pub struct Prefix {pub keys:Keys,pub state:State}
pub open spec fn linked<T:Transport,A:Authority,N:Initiator,B>(t:Trial<T,B>,p:Prefix,f:Algorithms,b:Limits,
    sched:Schedule,n:nat)->bool {
    protocol::legal(f,b,p.state) && match game::query_at::<T,A,N,B>(t,sched,n) {
        None=>true,Some((arc,q))=>arc==protocol::archive(p.state) && request(f,b,p.state,q) is Some
            && primitive_match::<A,N>(f,p.keys,q)
    }
}
pub open spec fn replay<T:Transport,A:Authority,N:Initiator,B>(t:Trial<T,B>,p:Prefix,f:Algorithms,b:Limits,
    sched:Schedule,n:nat)->Replay {
    let s=match game::query_at::<T,A,N,B>(t,sched,n) {None=>p.state,Some((_,q))=>send(f,p.keys,b,p.state,q)};
    Replay {calls:s.calls,verify:protocol::curve(f,p.keys),hash:protocol::hash(f,p.keys)}
}
pub open spec fn replays<T:Transport,A:Authority,N:Initiator,B>(ts:Seq<Trial<T,B>>,ps:Seq<Prefix>,f:Algorithms,b:Limits,
    sched:spec_fn(B)->Schedule,n:nat)->Seq<Replay> {
    Seq::new(ts.len(),|i:int| replay::<T,A,N,B>(ts[i],ps[i],f,b,sched(ts[i].tape.aux),n))
}
pub proof fn no_unmatched<T:Transport,A:Authority,N:Initiator,B>(ts:Seq<Trial<T,B>>,ps:Seq<Prefix>,f:Algorithms,b:Limits,
    sched:spec_fn(B)->Schedule,n:nat)
    requires ts.len()==ps.len(),forall|i:int| 0<=i<ts.len() ==> #[trigger] linked::<T,A,N,B>(
        ts[i],ps[i],f,b,sched(ts[i].tape.aux),n),
    ensures game::profile::<T,A,N,B>(ts,replays::<T,A,N,B>(ts,ps,f,b,sched,n),sched,n).unmatched==0,
    decreases ts.len(),
{
    if ts.len()>0 {
        let prior=ts.drop_last();let prefixes=ps.drop_last();
        assert forall|i:int| 0<=i<prior.len() implies #[trigger] linked::<T,A,N,B>(prior[i],prefixes[i],f,b,sched(prior[i].tape.aux),n) by {
            assert(prior[i]==ts[i] && prefixes[i]==ps[i]);
        }
        no_unmatched::<T,A,N,B>(prior,prefixes,f,b,sched,n);
        let rs=replays::<T,A,N,B>(ts,ps,f,b,sched,n);
        assert(rs.drop_last() =~= replays::<T,A,N,B>(prior,prefixes,f,b,sched,n));
        let t=ts.last();let p=ps.last();let d=sched(t.tape.aux);
        let i=ts.len()-1;assert(ts[i]==t && ps[i]==p);
        assert(linked::<T,A,N,B>(ts[i],ps[i],f,b,sched(ts[i].tape.aux),n));
        if let Some((a,q))=game::query_at::<T,A,N,B>(t,d,n) {submitted::<A,N>(f,p.keys,b,p.state,q);}
    }
}
pub proof fn bound<T:Transport,A:Authority,N:Initiator,D:Hash,B>(ts:Seq<Trial<T,B>>,ps:Seq<Prefix>,
    f:Algorithms,b:Limits,sched:spec_fn(B)->Schedule,observe:spec_fn(B,History)->bool,n:nat)
    requires ts.len()==ps.len(),forall|i:int| 0<=i<ts.len() ==> #[trigger] linked::<T,A,N,B>(ts[i],ps[i],f,b,sched(ts[i].tape.aux),n),
        forall|i:int| 0<=i<ts.len() ==> #[trigger] ex::ready::<T,A,N,D>(ts[i].tape.source,ts[i].audits,sched(ts[i].tape.aux),Seq::empty(),n),
    ensures ({let m=ex::score::<T,A,N,D,B>(ts,sched,observe,n);
        let loss=game::profile::<T,A,N,B>(ts,replays::<T,A,N,B>(ts,ps,f,b,sched,n),sched,n);
        loss.unmatched==0 && m.exceptional<=m.packet+m.uncovered+m.hardware+m.reused+loss.game
            && m.real<=m.ideal+m.exceptional && m.ideal<=m.real+m.exceptional}),
{
    no_unmatched::<T,A,N,B>(ts,ps,f,b,sched,n);
    game::coupled::<T,A,N,D,B>(ts,replays::<T,A,N,B>(ts,ps,f,b,sched,n),sched,observe,n);
}
}
