use vstd::prelude::*;
use crate::{client_approval_query_origin as provenance,
    binding_experiment as experiment, composition::Transport, effects::Hash,
    nitro_client::{Authority,Initiator}, policy, offer_verifier_queries as queries,
    receipt_attempts::{self,ApprovalRecord,Attempt}, receipt_experiment as adaptive,
    receipt_owner_signing as owner, receipt_gate as gate, signing_registry as registry,
    transcript::{self,History,Lane,Schedule}};

verus! {

pub struct Occurrence<'a> {
    pub wire:Seq<u8>, pub expected:policy::Policy<'a>, pub queries:Seq<queries::Query>,
    pub positions:Seq<int>, pub decision:int,
    pub clock:u64,
}
pub struct Audit<'a,K,A:Authority> {
    pub authority:A, pub identity:spec_fn(Seq<u8>)->K, pub rows:Seq<owner::Row<K>>,
    pub occurrence:spec_fn(History,Lane)->Occurrence<'a>,
}
impl<'a,K,A:Authority> Audit<'a,K,A> {
    pub open spec fn lookup(self,h:History,l:Lane)->Occurrence<'a> {
        (self.occurrence)(receipt_attempts::origin(h,l),l)
    }
    pub open spec fn through(self,decision:int)->Self {
        Audit {rows:self.rows.take(decision), ..self}
    }
    pub open spec fn missing(self)->bool {
        registry::run(&self.authority,self.identity,owner::events(self.rows)).missing
    }
    pub open spec fn unbacked<N:Initiator>(self,q:Occurrence)->bool {
        owner::unbacked::<K,A,N>(self.rows,self.identity,owner::checks(q.queries).last(),q.positions.last())
    }
    pub open spec fn gap(self,q:Occurrence)->bool {
        exists|i:int| #[trigger] registry::enrollment_gap(self.identity,owner::events(self.rows),
            q.positions,owner::checks(q.queries),i)
    }
    pub open spec fn linked<N:Initiator>(self,c:ApprovalRecord,q:Occurrence)->bool {
        let es=owner::events(self.rows);
        let cs=owner::checks(q.queries);
        &&& c.log==owner::epochs(self.rows,q.decision)
        &&& provenance::approved::<A,N>(&self.authority,q.expected,q.wire,&c.challenge,c.approval,q.clock,q.queries)
        &&& registry::embedded(es,q.positions,cs)
        &&& registry::enrolled(es,q.positions[0],(self.identity)(cs[0].key))
        &&& 0<=q.positions.last()<q.decision<=self.rows.len()
    }
}

// Require the logging/embedding evidence only for reached attempts that actually
// produce a receipt. A lane retains the occurrence from its original first poll.
pub open spec fn reached<T:Transport,A:Authority,N:Initiator,K>(s:adaptive::Source<T>,r:Audit<K,A>,
    f:Schedule,h:History,n:nat)->bool decreases n,
{
    if n==0 {true} else {match f(h) {None=>true,Some(p)=>{
        let a=adaptive::actual(s,h,p.lane);
        (match a {
            Attempt::Stopped=>true,
            Attempt::Established {report,context}=>gate::leakage(report).receipt ==>
                r.linked::<N>(context,r.lookup(h,p.lane)),
        }) && reached::<T,A,N,K>(s,r,f,h.push(transcript::next(h,p,a.writes())),(n-1) as nat)
    }}}
}

proof fn located<T:Transport,A:Authority,N:Initiator,K,B>(t:experiment::Trial<T,B>,r:Audit<K,A>,f:Schedule,h:History,n:nat)
    requires reached::<T,A,N,K>(t.tape.source,r,f,h,n),
    ensures ({let hit=experiment::first::<T,A,N>(t.tape.source,t.audits,t.tape.public,f,h,n);
        match hit {Some(v) if v.kind is Signed=>{
            match adaptive::actual(t.tape.source,v.at,v.poll.lane) {
                Attempt::Established{report:_,context:c}=> r.linked::<N>(c,r.lookup(v.at,v.poll.lane)),
                _=>false,
            }}, _=>true}}),
    decreases n,
{
    if n>0 {if let Some(p)=f(h) {
        let a=adaptive::actual(t.tape.source,h,p.lane);
        let e=a.events(|b| N::digest(b));
        if !adaptive::missing(a,t.tape.public,h,p) && !(e.receipt && !e.owner) {
            located::<T,A,N,K,B>(t,r,f,h.push(transcript::next(h,p,a.writes())),(n-1) as nat);
        }
    }}
}

pub enum Charge {Packet, Binding, Reuse, Unbacked, Delegation, Registry}

pub open spec fn reason<T:Transport,A:Authority,N:Initiator,K,B>(t:experiment::Trial<T,B>,r:Audit<K,A>,
    f:Schedule,n:nat)->Option<Charge> {
    match experiment::first::<T,A,N>(t.tape.source,t.audits,t.tape.public,f,Seq::empty(),n) {
        None=>None,
        Some(hit)=>Some(match hit.kind {
            experiment::Kind::Packet=>Charge::Packet,
            experiment::Kind::Signed(_)=>{
                let q=r.lookup(hit.at,hit.poll.lane);
                let a=adaptive::actual(t.tape.source,hit.at,hit.poll.lane);
                let e=a.events(|b| N::digest(b));
                if e.collision {Charge::Binding} else if e.reuse {Charge::Reuse}
                else if r.through(q.decision).unbacked::<N>(q) {Charge::Unbacked} else if r.through(q.decision).gap(q) {Charge::Delegation}
                else {Charge::Registry}
            }
        })
    }
}

proof fn prior_epochs<K>(rows:Seq<owner::Row<K>>,cut:int,n:int)
    requires 0<=n<=cut<=rows.len(),
    ensures owner::epochs(rows.take(cut),n)==owner::epochs(rows,n),
    decreases n,
{
    if n>0 {prior_epochs(rows,cut,n-1);assert(rows.take(cut)[n-1]==rows[n-1]);}
}

proof fn persists<K,A:Authority>(r:Audit<K,A>,cut:int)
    requires 0<=cut<=r.rows.len(),r.through(cut).missing(),
    ensures r.missing(),
{
    let p=&r.authority;let id=r.identity;
    let full=owner::events(r.rows);let past=owner::events(r.rows.take(cut));
    assert(past =~= full.take(cut));assert(past+full.skip(cut) =~= full);
    registry::table_correspondence(p,id,past);registry::table_correspondence(p,id,full);
    let j=choose|j:int| #[trigger] registry::missing_at(p,id,past,j);
    registry::causal(p,id,past,full.skip(cut),j);
    assert(registry::registry_bad(p,id,full));
}

pub proof fn first_charge<T:Transport,A:Authority,N:Initiator,D:Hash,K,B>(t:experiment::Trial<T,B>,r:Audit<K,A>,f:Schedule,n:nat)
    requires experiment::ready::<T,A,N,D>(t.tape.source,t.audits,f,Seq::empty(),n),
        reached::<T,A,N,K>(t.tape.source,r,f,Seq::empty(),n),
    ensures ({let hit=experiment::first::<T,A,N>(t.tape.source,t.audits,t.tape.public,f,Seq::empty(),n);
        let why=reason::<T,A,N,K,B>(t,r,f,n);
        &&& why is Some <==> hit is Some
        &&& why==Some(Charge::Packet) <==> hit is Some && hit.unwrap().kind is Packet
        &&& match why {None | Some(Charge::Packet)=>true, Some(k)=>{
            let v=hit.unwrap();let q=r.lookup(v.at,v.poll.lane);
            let a=adaptive::actual(t.tape.source,v.at,v.poll.lane);let e=a.events(|b| N::digest(b));
            &&& e.receipt && !e.owner
            &&& match k {Charge::Binding=>e.collision,Charge::Reuse=>e.reuse,Charge::Unbacked=>r.through(q.decision).unbacked::<N>(q),
                Charge::Delegation=>r.through(q.decision).gap(q),Charge::Registry=>r.through(q.decision).missing() && r.missing(),_=>false}
        }}
    }),
{
    experiment::detect::<T,A,N,D>(t.tape.source,t.audits,t.tape.public,f,Seq::empty(),n);
    located::<T,A,N,K,B>(t,r,f,Seq::empty(),n);
    let hit=experiment::first::<T,A,N>(t.tape.source,t.audits,t.tape.public,f,Seq::empty(),n);
    if let Some(v)=hit {if v.kind is Signed {
        let a=adaptive::actual(t.tape.source,v.at,v.poll.lane);let q=r.lookup(v.at,v.poll.lane);
        if let Attempt::Established{report:_,context:c}=a {
            owner::owner_from_approval::<K,A,N>(&r.authority,r.identity,r.rows,q.positions,q.decision,q.expected,q.wire,
                &c.challenge,c.approval,q.clock,q.queries);
            prior_epochs(r.rows,q.decision,q.decision);
            if r.through(q.decision).missing() {persists(r,q.decision);}

        }
    }}
}

pub struct Totals {
    pub packet:nat,pub binding:nat,pub reuse:nat,pub unbacked:nat,pub delegated:nat,
    pub registry_first:nat,pub registry_runs:nat,
}
impl Totals {
    pub open spec fn other(self)->nat {self.packet+self.binding+self.reuse+self.unbacked+self.delegated}
    pub open spec fn empty()->Totals {Totals{packet:0,binding:0,reuse:0,unbacked:0,delegated:0,registry_first:0,registry_runs:0}}
    pub open spec fn add(self,k:Option<Charge>,missing:bool,w:nat)->Totals {
        Totals {packet:self.packet+if k==Some(Charge::Packet){w}else{0nat},
            binding:self.binding+if k==Some(Charge::Binding){w}else{0nat},
            reuse:self.reuse+if k==Some(Charge::Reuse){w}else{0nat},
            unbacked:self.unbacked+if k==Some(Charge::Unbacked){w}else{0nat},
            delegated:self.delegated+if k==Some(Charge::Delegation){w}else{0nat},
            registry_first:self.registry_first+if k==Some(Charge::Registry){w}else{0nat},
            registry_runs:self.registry_runs+if missing{w}else{0nat}}
    }
}
pub open spec fn tally<T:Transport,A:Authority,N:Initiator,K,B>(ts:Seq<experiment::Trial<T,B>>,rs:Seq<Audit<K,A>>,
    sched:spec_fn(B)->Schedule,n:nat)->Totals decreases ts.len(),
{
    if ts.len()==0 {Totals::empty()} else {
        let t=ts.last();let r=rs.last();
        tally::<T,A,N,K,B>(ts.drop_last(),rs.drop_last(),sched,n).add(
            reason::<T,A,N,K,B>(t,r,sched(t.tape.aux),n),r.missing(),t.tape.weight)
    }
}
pub open spec fn admissible<T:Transport,A:Authority,N:Initiator,D:Hash,K,B>(t:experiment::Trial<T,B>,r:Audit<K,A>,f:Schedule,n:nat)->bool {
    t.tape.weight>0 ==> experiment::ready::<T,A,N,D>(t.tape.source,t.audits,f,Seq::empty(),n)
        && reached::<T,A,N,K>(t.tape.source,r,f,Seq::empty(),n)
}

pub proof fn adaptive_owner_bound<T:Transport,A:Authority,N:Initiator,D:Hash,K,B>(ts:Seq<experiment::Trial<T,B>>,
    rs:Seq<Audit<K,A>>,sched:spec_fn(B)->Schedule,observe:spec_fn(B,History)->bool,n:nat)
    requires ts.len()==rs.len(),forall|i:int| 0<=i<ts.len() ==> #[trigger] admissible::<T,A,N,D,K,B>(ts[i],rs[i],sched(ts[i].tape.aux),n),
    ensures ({
        let old=experiment::score::<T,A,N,D,B>(ts,sched,observe,n);let new=tally::<T,A,N,K,B>(ts,rs,sched,n);
        &&& old.real<=old.ideal+old.exceptional && old.ideal<=old.real+old.exceptional
        &&& old.exceptional<=old.first_hits<=old.total
        &&& new.other()+new.registry_first==old.first_hits
        &&& new.packet==old.packet && new.registry_first<=new.registry_runs<=old.total
        &&& old.exceptional<=new.other()+new.registry_runs
    }), decreases ts.len(),
{
    if ts.len()>0 {
        let prior=ts.drop_last();let prefix=rs.drop_last();
        assert forall|i:int| 0<=i<prior.len() implies #[trigger] admissible::<T,A,N,D,K,B>(prior[i],prefix[i],sched(prior[i].tape.aux),n)
            by {assert(prior[i]==ts[i] && prefix[i]==rs[i]);}
        adaptive_owner_bound::<T,A,N,D,K,B>(prior,prefix,sched,observe,n);
        let t=ts.last();let r=rs.last();let f=sched(t.tape.aux);
        if t.tape.weight>0 {
            assert(t==ts[ts.len()-1] && r==rs[ts.len()-1]);
            assert(admissible::<T,A,N,D,K,B>(t,r,f,n));
            let singleton=seq![t];
            assert forall|i:int| 0<=i<singleton.len() implies #[trigger] experiment::ready::<T,A,N,D>(
                singleton[i].tape.source,singleton[i].audits,sched(singleton[i].tape.aux),Seq::empty(),n)
                by {assert(singleton[i]==t);}
            experiment::reduction::<T,A,N,D,B>(singleton,sched,observe,n);
            assert(singleton.drop_last() =~= Seq::empty());
            reveal_with_fuel(experiment::score,2);
            first_charge::<T,A,N,D,K,B>(t,r,f,n);
        }
        let k=reason::<T,A,N,K,B>(t,r,f,n);
        match k {None=>{},Some(c)=>{match c {Charge::Packet=>{},Charge::Binding=>{},Charge::Reuse=>{},Charge::Unbacked=>{},Charge::Delegation=>{},Charge::Registry=>{}}}}
    }
}
}
