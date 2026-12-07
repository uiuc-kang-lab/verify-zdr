pub mod issuer_handoff {
use super::*;
use super::issuer_overlap::project;
use super::issuance_coupling::{self as ic,Log};
use super::issuance_law as law;
use super::issuance_refinement::VisibleEvent;
use super::stopped_public_observer::{self as stop,Item,Cut,Rule};
use super::stopped_public_law::{self as monitor,Prelude,Feed};
use confined_boundary::finite_oracle::Law;

verus! {
/// One reached population row, with the actual joint seed and retained open configuration.
pub struct Ticket<K,V,Q> {pub issuer:Log,pub seed:K,pub prelude:Seq<V>,pub live:Option<Q>}
pub type Seen<K,E>=(K,Cut<E>);
pub type Checkpoint<K,E>=(Cut<E>,Seen<K,E>);
pub type Complete<K,E>=(Checkpoint<K,E>,Seen<K,E>);
pub type Kept<K,E,V,Q>=(Checkpoint<K,E>,Option<(Seq<V>,Q)>);

#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(E)]
pub struct Experiment<K,V,Q,S,C,P,U,A,E> {
    pub issuer_rule:Rule<(),E>, pub issuer_pre:Prelude<VisibleEvent,E>,
    pub rule:Rule<K,E>, pub pre:Prelude<V,E>, pub feed:Feed<V,P,E>,
    pub trial:spec_fn(Q)->Trial<S,C,P,U,A>,
    pub world:spec_fn(Q)->World<S,C,P,U,A>,
}

pub open spec fn raw<K,V,Q>(x:Ticket<K,V,Q>)->Log{x.issuer}

impl<K,V,Q,S,C,P,U,A,E> Experiment<K,V,Q,S,C,P,U,A,E> {
    pub open spec fn issuer(self,w:Log)->Cut<E> {
        stop::cut((),self.issuer_rule,monitor::expand(ic::flatten(w),self.issuer_pre))
    }
    pub open spec fn prefix(self,x:Ticket<K,V,Q>)->Seen<K,E> {
        (x.seed,stop::cut(x.seed,self.rule,monitor::expand(x.prelude,self.pre)))
    }
    pub open spec fn checkpoint(self,x:Ticket<K,V,Q>)->Checkpoint<K,E> {
        (self.issuer(x.issuer),self.prefix(x))
    }
    pub open spec fn execute(self,q:Q)->History<P>{
        let t=(self.trial)(q); run((self.world)(q),t.env,t.host,t.state,Seq::empty(),t.tape)
    }
    pub open spec fn final_cut(self,x:Ticket<K,V,Q>)->Seen<K,E> {
        let h=match x.live {Some(q)=>self.execute(q),None=>Seq::empty()};
        let stream=monitor::host_stream((x.prelude,h),self.pre,self.feed);
        (x.seed,stop::cut(x.seed,self.rule,stream))
    }
    pub open spec fn joint(self,x:Ticket<K,V,Q>)->Complete<K,E> {
        (self.checkpoint(x),self.final_cut(x))
    }
    pub open spec fn keep(self,x:Ticket<K,V,Q>)->Kept<K,E,V,Q> {
        let c=self.checkpoint(x);
        (c,if c.1.1.done() {None} else {match x.live {Some(q)=>Some((x.prelude,q)),None=>None}})
    }
    pub open spec fn resume(self,z:Kept<K,E,V,Q>)->Complete<K,E>{
        let c=z.0;
        (c,match z.1 {
            None=>c.1,
            Some((pre,q))=>(c.1.0,stop::cut(c.1.0,self.rule,monitor::host_stream((pre,self.execute(q)),self.pre,self.feed))),
        })
    }

    /// A prefix cutoff suppresses the continuation even if a retained worker/coin tape exists.
    pub proof fn materializes(self,x:Ticket<K,V,Q>)
        ensures self.resume(self.keep(x))==self.joint(x),
            self.prefix(x).1.done() || x.live.is_none() ==> self.final_cut(x)==self.prefix(x) && self.keep(x).1.is_none(),
    {
        let prefix=monitor::expand(x.prelude,self.pre);
        let history=match x.live {Some(q)=>self.execute(q),None=>Seq::empty()};
        let full=monitor::host_stream((x.prelude,history),self.pre,self.feed);
        assert(full.take(prefix.len() as int) =~= prefix);
        if self.prefix(x).1.done(){stop::prefix(x.seed,self.rule,full,prefix.len() as int);}
        if x.live.is_none(){assert(host_history(history) =~= Seq::empty());assert(full =~= prefix);}
    }
}

pub struct Ledger {
    pub claims:nat,pub responses:nat,pub issuer_erased:nat,pub setup:nat,pub continuation:nat,
    pub boundary_erased:nat,pub protected:nat,
}
impl Ledger {
    pub open spec fn public_gap(self)->int {
        self.claims+self.responses-self.issuer_erased+self.setup+self.continuation-self.boundary_erased
    }
    /// Available before running the suffix. Omit the favorable final boundary erasure credit.
    pub open spec fn prefix_bound(self)->int {
        self.claims+self.responses-self.issuer_erased+self.setup+self.protected
    }
}

pub open spec fn ledger<K,V,Q,S,C,P,U,A,E>(l:Law<Ticket<K,V,Q>>,r:Law<Ticket<K,V,Q>>,ex:Experiment<K,V,Q,S,C,P,U,A,E>)->Ledger {
    let raw=|t:Ticket<K,V,Q>|t.issuer;
    let logged=|t:Ticket<K,V,Q>|ex.issuer(t.issuer);
    let check=|t:Ticket<K,V,Q>|ex.checkpoint(t);
    let joint=|t:Ticket<K,V,Q>|ex.joint(t);
    let keep=|t:Ticket<K,V,Q>|ex.keep(t);
    let final_v=|t:Ticket<K,V,Q>|ex.final_cut(t);
    let a=project(l,raw);let b=project(r,raw);
    let charge=ic::charges(a,b,ic::horizon(a,b));
    Ledger{claims:charge.0,responses:charge.1,
        issuer_erased:law::increment(l,r,logged,raw,|w:Log|ex.issuer(w)),
        setup:law::increment(l,r,logged,check,|c:Checkpoint<K,E>|c.0),
        continuation:law::increment(l,r,check,joint,|z:Complete<K,E>|z.0),
        boundary_erased:law::increment(l,r,final_v,joint,|z:Complete<K,E>|z.1),
        protected:law::increment(l,r,check,keep,|z:Kept<K,E,V,Q>|z.0)}
}

/// Signs and denominators come from the two original finite populations, without matching runs.
pub proof fn exact<K,V,Q,S,C,P,U,A,E>(l:Law<Ticket<K,V,Q>>,r:Law<Ticket<K,V,Q>>,ex:Experiment<K,V,Q,S,C,P,U,A,E>,
    test:spec_fn(Seen<K,E>)->bool)
    ensures ({
        let d=ledger(l,r,ex);
        let a=project(l,|t:Ticket<K,V,Q>|ex.final_cut(t));let b=project(r,|t:Ticket<K,V,Q>|ex.final_cut(t));
        &&& law::variation(a,b)==d.public_gap()
        &&& law::score(a,b,law::best(a,b))==d.public_gap()
        &&& -d.public_gap()<=law::score(a,b,test)<=d.public_gap()
        &&& d.continuation<=d.protected && d.public_gap()<=d.prefix_bound()
    }),
{
    let raw=|t:Ticket<K,V,Q>|t.issuer;
    let logged=|t:Ticket<K,V,Q>|ex.issuer(t.issuer);
    let check=|t:Ticket<K,V,Q>|ex.checkpoint(t);
    let joint=|t:Ticket<K,V,Q>|ex.joint(t);
    let keep=|t:Ticket<K,V,Q>|ex.keep(t);
    let final_v=|t:Ticket<K,V,Q>|ex.final_cut(t);
    let a=project(l,raw);let b=project(r,raw);
    ic::exact(a,b);
    law::refinement(l,r,logged,raw,|w:Log|ex.issuer(w));
    law::refinement(l,r,logged,check,|c:Checkpoint<K,E>|c.0);
    law::refinement(l,r,check,joint,|z:Complete<K,E>|z.0);
    law::refinement(l,r,final_v,joint,|z:Complete<K,E>|z.1);
    law::refinement(l,r,check,keep,|z:Kept<K,E,V,Q>|z.0);
    assert forall|t:Ticket<K,V,Q>| #[trigger] ex.joint(t)==ex.resume(ex.keep(t)) by {ex.materializes(t);}
    law::refinement(l,r,joint,keep,|z:Kept<K,E,V,Q>|ex.resume(z));
    law::both(project(l,final_v),project(r,final_v),test);
}
pub proof fn guessing<K,V,Q,S,C,P,U,A,E>(l:Law<Ticket<K,V,Q>>,r:Law<Ticket<K,V,Q>>,ex:Experiment<K,V,Q,S,C,P,U,A,E>,
    test:spec_fn(Seen<K,E>)->bool)
    ensures ({
        let final_v=|t:Ticket<K,V,Q>|ex.final_cut(t);
        let a=project(l,final_v);let b=project(r,final_v);let d=ledger(l,r,ex);
        let left=confined_boundary::finite_oracle::weight(l);let right=confined_boundary::finite_oracle::weight(r);
        let tickets=law::count(a,test)*right+law::count(b,|s:Seen<K,E>|!test(s))*left;
        let best=law::best(a,b);
        &&& tickets<=left*right+d.public_gap() && tickets<=left*right+d.prefix_bound()
        &&& law::count(a,best)*right+law::count(b,|s:Seen<K,E>|!best(s))*left==left*right+d.public_gap()
    }),
{
    let final_v=|t:Ticket<K,V,Q>|ex.final_cut(t);
    let a=project(l,final_v);let b=project(r,final_v);let best=law::best(a,b);
    law::mapped(l,final_v,test);law::mapped(r,final_v,test);
    law::complement(b,test);law::complement(b,best);exact(l,r,ex,test);
    let left=confined_boundary::finite_oracle::weight(l);let right=confined_boundary::finite_oracle::weight(r);
    assert(law::count(b,test)*left+law::count(b,|s:Seen<K,E>|!test(s))*left==left*right) by(nonlinear_arith)
        requires law::count(b,test)+law::count(b,|s:Seen<K,E>|!test(s))==right;
    assert(law::count(b,best)*left+law::count(b,|s:Seen<K,E>|!best(s))*left==left*right) by(nonlinear_arith)
        requires law::count(b,best)+law::count(b,|s:Seen<K,E>|!best(s))==right;
}
}
}

pub mod issuer_handoff_criterion {
use super::*;
use super::issuer_handoff::*;
use super::issuance_law as law;
use super::issuer_overlap::project;
use confined_boundary::finite_oracle::{self as dist,Law,weight};
use confined_boundary::receipt_public_law::{atom,indicator};
verus! {
proof fn tail_atom<X>(a:Law<X>,key:X)
    requires a.len()>0,
    ensures atom(a,key)==atom(a.drop_last(),key)+(if a.last().0==key {a.last().1}else{0nat}),
{
    let q=dist::atom(key);
    assert(dist::expectation(a,q)==dist::expectation(a.drop_last(),q)+a.last().1*q(a.last().0));
}

/// The stopped fibre has precisely the original cell mass at None and zero at every Some.
proof fn closed_atom<K,V,Q,S,C,P,U,A,E>(rows:Law<Ticket<K,V,Q>>,ex:Experiment<K,V,Q,S,C,P,U,A,E>,
    key:Kept<K,E,V,Q>)
    requires key.0.1.1.done(),
    ensures atom(project(rows,|x:Ticket<K,V,Q>|ex.keep(x)),key)==
        if key.1.is_none(){atom(project(rows,|x:Ticket<K,V,Q>|ex.checkpoint(x)),key.0)}else{0nat},
    decreases rows.len(),
{
    let keep=|x:Ticket<K,V,Q>|ex.keep(x);let check=|x:Ticket<K,V,Q>|ex.checkpoint(x);
    let a=project(rows,keep);let b=project(rows,check);
    if rows.len()>0 {
        let p=rows.drop_last();let (t,m)=rows.last();
        closed_atom(p,ex,key);
        assert(a.drop_last() =~= project(p,keep));assert(b.drop_last() =~= project(p,check));
        assert(a.last()==(keep(t),m));assert(b.last()==(check(t),m));
        tail_atom(a,key);tail_atom(b,key.0);
        if key.1.is_none(){assert((keep(t)==key)==(check(t)==key.0));}
        else{assert(keep(t)!=key);}
    }
}

proof fn zeros<X>(a:Law<X>,b:Law<X>,prior:spec_fn(X)->bool,scan:Law<X>)
    requires forall|x:X|#[trigger]law::penalty(a,b,prior,x)==0,
    ensures law::sum_penalties(a,b,prior,scan)==0,decreases scan.len(),
{if scan.len()>0{zeros(a,b,prior,scan.drop_last());}}

/// Test only open checkpoint cells. Sign concordance is weaker than identical
/// conditional laws. On a coarse tie, a positive fine signed atom would add loss.
pub proof fn open_criterion<K,V,Q,S,C,P,U,A,E>(l:Law<Ticket<K,V,Q>>,r:Law<Ticket<K,V,Q>>,ex:Experiment<K,V,Q,S,C,P,U,A,E>)
    requires ({
        let keep=|x:Ticket<K,V,Q>|ex.keep(x);let check=|x:Ticket<K,V,Q>|ex.checkpoint(x);
        let a=project(l,keep);let b=project(r,keep);let c=project(l,check);let d=project(r,check);
        forall|z:Kept<K,E,V,Q>|!z.0.1.1.done() ==> {
            let f=#[trigger]law::signed(a,b,z);let g=law::signed(c,d,z.0);
            (f>0 ==> g>0) && (f<0 ==> g<=0)
        }
    }),
    ensures ledger(l,r,ex).protected==0 && ledger(l,r,ex).continuation==0,
{
    let keep=|x:Ticket<K,V,Q>|ex.keep(x);let check=|x:Ticket<K,V,Q>|ex.checkpoint(x);
    let a=project(l,keep);let b=project(r,keep);let c=project(l,check);let d=project(r,check);
    let old=|z:Kept<K,E,V,Q>|law::best(c,d)(z.0);
    law::mapped(l,keep,|_:Kept<K,E,V,Q>|false);law::mapped(r,keep,|_:Kept<K,E,V,Q>|false);
    law::mapped(l,check,|_:Checkpoint<K,E>|false);law::mapped(r,check,|_:Checkpoint<K,E>|false);
    assert forall|z:Kept<K,E,V,Q>|#[trigger]law::penalty(a,b,old,z)==0 by {
        if z.0.1.1.done() {
            closed_atom(l,ex,z);closed_atom(r,ex,z);
            if z.1.is_some() {assert(law::signed(a,b,z)==0);}
            else{assert(law::signed(a,b,z)==law::signed(c,d,z.0));}
        }
        assert(law::signed(a,b,z)>0 ==> law::signed(c,d,z.0)>0);
    }
    zeros(a,b,old,a+b);
    let forget=|z:Kept<K,E,V,Q>|z.0;
    assert((|z:Kept<K,E,V,Q>|law::best(c,d)(forget(z))) =~= old);
    assert(law::increment(l,r,check,keep,forget)==law::sum_penalties(a,b,old,a+b));
    assert(ledger(l,r,ex).protected==law::increment(l,r,check,keep,forget));
    exact(l,r,ex,|_:Seen<K,E>|false);
}
}
}
