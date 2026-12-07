//! Stop at the first source discrepancy or unauthorized receipt in each adaptive run.
use vstd::prelude::*;
use crate::{binding_monitor::{self as mon,Audit,Reason},composition::Transport,effects::Hash,
    nitro_client::{Authority,Initiator},receipt_attempts::{self,Attempt},receipt_experiment::{self as app,Source},
    receipt_schedule::{self as sim,Public},transcript::{self,History,Lane,Poll,Schedule}};
verus! {
pub type Audits = spec_fn(History,Lane)->Option<Audit>;
pub struct Trial<T:Transport,B> {pub tape:app::Tape<T,B>,pub audits:Audits}
pub enum Kind {Packet,Signed(Reason)}
pub struct Hit {pub at:History,pub poll:Poll,pub kind:Kind}
pub open spec fn audit(g:Audits,h:History,l:Lane)->Option<Audit> {g(receipt_attempts::origin(h,l),l)}
pub open spec fn ready<T:Transport,A:Authority,N:Initiator,D:Hash>(s:Source<T>,g:Audits,
    f:Schedule,h:History,n:nat)->bool decreases n {
    if n==0 {true} else {match f(h) {None=>true,Some(p)=>{
        let a=app::actual(s,h,p.lane);let t=audit(g,h,p.lane);
        a.valid::<D>(|b| N::digest(b))
        && (match a {Attempt::Stopped=>true,Attempt::Established {report:_,context:c}=>
            t is Some && mon::checked::<A,N>(c,t.unwrap())})
        && ready::<T,A,N,D>(s,g,f,h.push(transcript::next(h,p,a.writes())),(n-1) as nat)
    }}}
}
pub open spec fn first<T:Transport,A:Authority,N:Initiator>(s:Source<T>,g:Audits,pubdata:Public,
    f:Schedule,h:History,n:nat)->Option<Hit> decreases n {
    if n==0 {None} else {match f(h) {None=>None,Some(p)=>{
        let a=app::actual(s,h,p.lane);let e=a.events(|b| N::digest(b));
        if app::missing(a,pubdata,h,p) {Some(Hit {at:h,poll:p,kind:Kind::Packet})}
        else if e.receipt && !e.owner {
            match a {Attempt::Stopped=>None,Attempt::Established {report:_,context:c}=>Some(Hit {
                at:h,poll:p,kind:Kind::Signed(mon::select::<A,N>(c,audit(g,h,p.lane).unwrap()))})}
        } else {first::<T,A,N>(s,g,pubdata,f,h.push(transcript::next(h,p,a.writes())),(n-1) as nat)}
    }}}
}
pub open spec fn witnessed<T:Transport,A:Authority,N:Initiator>(s:Source<T>,g:Audits,pubdata:Public,
    f:Schedule,hit:Hit)->bool {
    let h=hit.at;let p=hit.poll;let a=app::actual(s,h,p.lane);let t=audit(g,h,p.lane);
    f(h)==Some(p) && match hit.kind {
        Kind::Packet=>app::missing(a,pubdata,h,p),
        Kind::Signed(reason)=>match a {
            Attempt::Stopped=>false,
            Attempt::Established {report:_,context:c}=>t is Some && mon::checked::<A,N>(c,t.unwrap())
                && a.events(|b| N::digest(b)).receipt && !a.events(|b| N::digest(b)).owner
                && reason !is Owned && mon::valid::<A,N>(reason,c,t.unwrap()),
        }
    }
}
pub proof fn detect<T:Transport,A:Authority,N:Initiator,D:Hash>(s:Source<T>,g:Audits,p:Public,
    f:Schedule,h:History,n:nat)
    requires ready::<T,A,N,D>(s,g,f,h,n),
    ensures app::admissible::<T,D>(s,f,h,n,|b| N::digest(b)),({
        let v=app::inspect(s,p,f,h,n,|b| N::digest(b));
        match first::<T,A,N>(s,g,p,f,h,n) {
            None=>v.count.unauthorized.len()==0 && v.count.packets.len()==0,
            Some(hit)=>witnessed::<T,A,N>(s,g,p,f,hit) && h.len()<=hit.at.len()<h.len()+n
                && hit.at==v.history.take(hit.at.len() as int)
        }
    }),
    decreases n,
{
    if n>0 {if let Some(poll)=f(h) {
        let a=app::actual(s,h,poll.lane);let next=h.push(transcript::next(h,poll,a.writes()));
        let prior=app::inspect(s,p,f,next,(n-1) as nat,|b| N::digest(b));
        detect::<T,A,N,D>(s,g,p,f,next,(n-1) as nat);
        app::path::<T,D>(s,p,f,next,(n-1) as nat,|b| N::digest(b));
        prefix::<T,D>(s,p,f,next,(n-1) as nat,|b| N::digest(b));
        assert(h =~= prior.history.take(h.len() as int));
        if !app::missing(a,p,h,poll) && a.events(|b| N::digest(b)).receipt && !a.events(|b| N::digest(b)).owner {
            if let Attempt::Established {report:_,context:c}=a {
                let t=audit(g,h,poll.lane).unwrap();mon::classify::<A,N>(c,t);
            }
        }
    }}
}
proof fn prefix<T:Transport,D:Hash>(s:Source<T>,p:Public,f:Schedule,h:History,n:nat,d:spec_fn(Seq<u8>)->[u8;32])
    ensures h==app::inspect(s,p,f,h,n,d).history.take(h.len() as int),
        h.len()<=app::inspect(s,p,f,h,n,d).history.len(),
    decreases n,
{
    if n>0 {if let Some(poll)=f(h) {
        let a=app::actual(s,h,poll.lane);let next=h.push(transcript::next(h,poll,a.writes()));
        prefix::<T,D>(s,p,f,next,(n-1) as nat,d);
        let v=app::inspect(s,p,f,next,(n-1) as nat,d);
        assert(h =~= v.history.take(h.len() as int));
    } else {assert(h =~= h.take(h.len() as int));}} else {assert(h =~= h.take(h.len() as int));}
}
pub struct Mass {pub total:nat,pub real:nat,pub ideal:nat,pub exceptional:nat,pub first_hits:nat,
    pub packet:nat,pub uncovered:nat,pub hardware:nat,pub reused:nat,pub game:nat}
impl Mass {
    pub open spec fn zero()->Mass {Mass {total:0,real:0,ideal:0,exceptional:0,first_hits:0,packet:0,uncovered:0,hardware:0,reused:0,game:0}}
    pub open spec fn charges(self)->nat {self.packet+self.uncovered+self.hardware+self.reused+self.game}
}
pub open spec fn score<T:Transport,A:Authority,N:Initiator,D:Hash,B>(tapes:Seq<Trial<T,B>>,f:spec_fn(B)->Schedule,
    observe:spec_fn(B,History)->bool,n:nat)->Mass decreases tapes.len() {
    if tapes.len()==0 {Mass::zero()} else {
        let prev=score::<T,A,N,D,B>(tapes.drop_last(),f,observe,n);let t=tapes.last();let z=t.tape;
        let h=Seq::empty();let w=z.weight;let s=f(z.aux);let r=app::inspect(z.source,z.public,s,h,n,|b| N::digest(b));
        let sim=sim::run::<D>(z.public,s,sim::empty(),n);let hit=first::<T,A,N>(z.source,t.audits,z.public,s,h,n);
        let k=hit.unwrap().kind;let found=hit is Some;
        Mass {total:prev.total+w,real:prev.real+if observe(z.aux,r.history) {w} else {0nat},
            ideal:prev.ideal+if observe(z.aux,sim.view) {w} else {0nat},
            exceptional:prev.exceptional+if r.history!=sim.view || r.count.unauthorized.len()>0 {w} else {0nat},
            first_hits:prev.first_hits+if found {w} else {0nat},
            packet:prev.packet+if found && k is Packet {w} else {0nat},
            uncovered:prev.uncovered+if found && k is Signed && k->Signed_0 is Uncovered {w} else {0nat},
            hardware:prev.hardware+if found && k is Signed && k->Signed_0 is Provisioning {w} else {0nat},
            reused:prev.reused+if found && k is Signed && k->Signed_0 is KeyReuse {w} else {0nat},
            game:prev.game+if found && k is Signed && k->Signed_0 is Game {w} else {0nat}}
    }
}
pub proof fn reduction<T:Transport,A:Authority,N:Initiator,D:Hash,B>(ts:Seq<Trial<T,B>>,f:spec_fn(B)->Schedule,
    o:spec_fn(B,History)->bool,n:nat)
    requires forall|i:int| 0<=i<ts.len() ==> #[trigger] ready::<T,A,N,D>(
        ts[i].tape.source,ts[i].audits,f(ts[i].tape.aux),Seq::empty(),n),
    ensures ({let m=score::<T,A,N,D,B>(ts,f,o,n);
       m.real<=m.ideal+m.exceptional && m.ideal<=m.real+m.exceptional
       && m.charges()==m.first_hits && m.exceptional<=m.charges()<=m.total && m.game<=m.charges()}),
    decreases ts.len(),
{
    if ts.len()>0 {
        let prior=ts.drop_last();
        assert forall|i:int| 0<=i<prior.len() implies #[trigger] ready::<T,A,N,D>(
            prior[i].tape.source,prior[i].audits,f(prior[i].tape.aux),Seq::empty(),n) by {assert(prior[i]==ts[i]);}
        reduction::<T,A,N,D,B>(prior,f,o,n);
        let t=ts.last();let z=t.tape;let sched=f(z.aux);let h=Seq::empty();
        detect::<T,A,N,D>(z.source,t.audits,z.public,sched,h,n);
        app::path::<T,D>(z.source,z.public,sched,h,n,|b| N::digest(b));
        sim::cached_budget::<D>(z.public,sched,n);
        let hit=first::<T,A,N>(z.source,t.audits,z.public,sched,h,n);
        if let Some(v)=hit {
            match v.kind {Kind::Packet=>{},Kind::Signed(r)=>{match r {
                Reason::Owned=>{},Reason::Game(_)=>{},Reason::Uncovered=>{},Reason::Provisioning(_)=>{},Reason::KeyReuse=>{}
            }}}
        }
    }
}
}
