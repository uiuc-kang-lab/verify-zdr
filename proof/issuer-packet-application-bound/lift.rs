pub mod issuer_trial_lift {
use super::*;
use causal_coin_tree::Tape;
use trial_sampling::{Sampling,Observer,Horizon,sample,tickets,trials};
use issuer_handoff::{self as hand,Ticket,Experiment,Seen};
use issuer_overlap::project;
use issuance_coupling::Log;
use issuance_law as law;
use stopped_public_law as monitor;
use stopped_public_observer::{self as stop,Cut};
use application_prefix::{self as ap,Word,TestCut};
use vstd::prelude::*;

verus! {
// The joint application compiles its own copy of finite_oracle; the issuer imports the
// boundary crate. Prove equality for every weighted test, including zero-weight rows.
pub proof fn same_units<X>(xs:Law<X>,f:spec_fn(X)->nat)
    ensures weight(xs)==confined_boundary::finite_oracle::weight(xs),
        expectation(xs,f)==confined_boundary::finite_oracle::expectation(xs,f),decreases xs.len(),
{if xs.len()>0{same_units(xs.drop_last(),f);}}
pub proof fn bounded_count<X>(xs:Law<X>,test:spec_fn(X)->bool)
    ensures law::count(xs,test)<=weight(xs),
{same_units(xs,|_:X|0nat);law::complement(xs,test);}
pub enum Method { Exact, BeforeSuffix, Branching }
pub struct Before<V> {pub issuer:Log,pub prelude:Seq<V>}
pub type Row<V,J> = Ticket<(),V,J>;

#[verifier::reject_recursive_types(Z)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(J)]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(E)]
pub struct Arm<Z,V,J,S,C,P,U,A,E>{
    pub source:Law<Row<V,J>>,
    pub ex:Experiment<(),V,J,S,C,P,U,A,E>,
    pub before:spec_fn(Z)->Before<V>,
    pub open:spec_fn(Seq<V>)->bool,
    pub embed:spec_fn(Z,Trial<S,C,P,U,A>)->J,
}

impl<Z,V,J,S,C,P,U,A,E> Arm<Z,V,J,S,C,P,U,A,E>{
    pub open spec fn tag(self,z:Z,t:Trial<S,C,P,U,A>)->Row<V,J>{
        let b=(self.before)(z);
        Ticket{issuer:b.issuer,seed:(),prelude:b.prelude,
            live:if (self.open)(b.prelude){Some((self.embed)(z,t))}else{None}}
    }
    pub open spec fn labels(self,p:Sampling<Z,S,C>,o:Observer<Z,P,U,A>,h:Horizon)->spec_fn((Z,Tape))->Row<V,J>{
        |b:(Z,Tape)|self.tag(b.0,sample(p,o,h,b.0,b.1))
    }
    pub open spec fn reference(self,p:Sampling<Z,S,C>,o:Observer<Z,P,U,A>,h:Horizon,setup:Law<Z>)->Law<Row<V,J>>{
        project(tickets(setup,h.bits()),self.labels(p,o,h))
    }
    pub open spec fn public_test(self,z:Z,test:TestCut<E>)->Test<P>{
        let pre=(self.before)(z).prelude;
        |history:History<P>|test(stop::cut((),self.ex.rule,
            monitor::host_stream((pre,if (self.open)(pre){history}else{Seq::empty()}),self.ex.pre,self.ex.feed)))
    }
    pub open spec fn bound_to(self,z:Z,t:Trial<S,C,P,U,A>,world:World<S,C,P,U,A>,
        env:Env<P,U>,host:Host<P,A>,test:TestCut<E>)->bool{
        let q=(self.embed)(z,t);
        &&& t.env==env && t.host==host && t.test==self.public_test(z,test)
        &&& (self.open)((self.before)(z).prelude) ==> (self.ex.trial)(q)==t && (self.ex.world)(q)==world
    }
    pub open spec fn admitted(self,p:Sampling<Z,S,C>,o:Observer<Z,P,U,A>,h:Horizon,setup:Law<Z>,
        world:World<S,C,P,U,A>,env:Env<P,U>,host:Host<P,A>,test:TestCut<E>)->bool{
        let draws=tickets(setup,h.bits());
        &&& forall|i:int|0<=i<draws.len() && (#[trigger]draws[i]).1>0 ==> {
            let (z,b)=draws[i].0;self.bound_to(z,sample(p,o,h,z,b),world,env,host,test)}
        &&& forall|i:int|0<=i<self.source.len() && (#[trigger]self.source[i]).1>0 ==> {
            let row=self.source[i].0;
            &&& row.live.is_some()==(self.open)(row.prelude)
            &&& row.live matches Some(q) ==> (self.ex.trial)(q).env==env && (self.ex.trial)(q).host==host
        }
    }
    pub open spec fn votes(self,rows:Law<Row<V,J>>,f:TestCut<E>)->nat {
        law::count(rows,|t:Row<V,J>|f(self.ex.final_cut(t).1))
    }
    pub open spec fn word(self,t:Row<V,J>)->Word<E>{
        let h=match t.live {Some(q)=>self.ex.execute(q),None=>Seq::empty()};
        monitor::host_stream((t.prelude,h),self.ex.pre,self.ex.feed)
    }
    pub open spec fn wordlaw(self,rows:Law<Row<V,J>>)->Law<Word<E>>{project(rows,|x:Row<V,J>|self.word(x))}
    pub open spec fn can_use(self,base:Law<Row<V,J>>,how:Method)->bool{
        if how==Method::Branching{
            let l=self.wordlaw(self.source);let r=self.wordlaw(base);
            ap::branching::shared_next(l,r,(),self.ex.rule,Seq::empty(),branching_root::longest(l)+1)
        } else {true}
    }
    pub open spec fn charge(self,base:Law<Row<V,J>>,how:Method)->int {
        match how {
            Method::Exact=>hand::ledger(self.source,base,self.ex).public_gap(),
            Method::BeforeSuffix=>hand::ledger(self.source,base,self.ex).prefix_bound(),
            Method::Branching=>0,
        }
    }
    proof fn word_votes(self,rows:Law<Row<V,J>>,f:TestCut<E>)
        ensures weight(self.wordlaw(rows))==weight(rows),ap::left_vote(self.wordlaw(rows),(),self.ex.rule,Seq::empty(),f)==self.votes(rows,f),
    {
        let g=|w:Word<E>|f(stop::cut((),self.ex.rule,w)); let get=|x:Row<V,J>|self.word(x);
        same_units(rows,|_:Row<V,J>|0nat);same_units(self.wordlaw(rows),confined_boundary::receipt_public_law::indicator(g));
        assert(self.wordlaw(rows)==project(rows,get));
        law::mapped(rows,get,g);ap::root_votes(self.wordlaw(rows),g);
        assert((|t:Row<V,J>|g(get(t))) =~= (|t:Row<V,J>|f(self.ex.final_cut(t).1)));
        assert(confined_boundary::receipt_public_law::indicator(g) =~= (|w:Word<E>|if g(w){1nat}else{0nat}));
    }
    /// Both signs use one charge on the chosen arm. A stopped and a protected label are never added twice.
    pub proof fn transfer(self,base:Law<Row<V,J>>,f:TestCut<E>,how:Method)
        requires weight(self.source)>0,weight(base)>0,self.can_use(base,how),
        ensures ({
            let x=self.votes(self.source,f);let y=self.votes(base,f);let a=weight(self.source);let b=weight(base);
            let e=self.charge(base,how); &&& 0<=e &&& -e <= x*b-y*a <= e
        }),
    {
        let pass=|v:Seen<(),E>|f(v.1);let view=|t:Row<V,J>|self.ex.final_cut(t);
        same_units(self.source,|_:Row<V,J>|0nat);same_units(base,|_:Row<V,J>|0nat);
        hand::exact(self.source,base,self.ex,pass);
        law::mapped(self.source,view,pass);law::mapped(base,view,pass);
        assert((|t:Row<V,J>|pass(view(t))) =~= (|t:Row<V,J>|f(self.ex.final_cut(t).1)));
        if how==Method::Branching{
            let l=self.wordlaw(self.source);let r=self.wordlaw(base);
            self.word_votes(self.source,f);self.word_votes(base,f);
            branching_root::normalize(l,r,(),self.ex.rule,f);
            assert(weight(base)*self.votes(self.source,f)==self.votes(self.source,f)*weight(base)) by(nonlinear_arith);
            assert(weight(self.source)*self.votes(base,f)==self.votes(base,f)*weight(self.source)) by(nonlinear_arith);
        }
    }
    proof fn row_vote(self,z:Z,t:Trial<S,C,P,U,A>,world:World<S,C,P,U,A>,env:Env<P,U>,host:Host<P,A>,test:TestCut<E>)
        requires self.bound_to(z,t,world,env,host,test),
        ensures (if test(self.ex.final_cut(self.tag(z,t)).1){1nat}else{0nat})==bit(world,t),
    {
        let b=(self.before)(z);let q=(self.embed)(z,t);
        if (self.open)(b.prelude) {
            assert((self.ex.trial)(q)==t && (self.ex.world)(q)==world);
            assert(self.ex.execute(q)==run(world,t.env,t.host,t.state,Seq::empty(),t.tape));
        }
        assert(t.test==self.public_test(z,test));
    }
    pub proof fn represented(self,p:Sampling<Z,S,C>,o:Observer<Z,P,U,A>,h:Horizon,setup:Law<Z>,
        world:World<S,C,P,U,A>,env:Env<P,U>,host:Host<P,A>,test:TestCut<E>)
        requires self.admitted(p,o,h,setup,world,env,host,test),
        ensures ({let base=self.reference(p,o,h,setup);let ts=trials(p,o,h,setup);
            &&& weight(base)==weight(ts) && self.votes(base,test)==shared_bit::accepts(world,ts)}),
    {
        let bs=tickets(setup,h.bits());let get=self.labels(p,o,h);let make=|b:(Z,Tape)|sample(p,o,h,b.0,b.1);
        let pass=|t:Row<V,J>|test(self.ex.final_cut(t).1);let selected=|t:Trial<S,C,P,U,A>|bit(world,t);
        let v=|b:(Z,Tape)|if pass(get(b)){1nat}else{0nat};let w=|b:(Z,Tape)|selected(make(b));
        same_units(bs,v);same_units(self.reference(p,o,h,setup),|_:Row<V,J>|0nat);
        law::mapped(bs,get,pass);weighted_push(bs,make,selected);
        assert(trials(p,o,h,setup)==pushforward(bs,make));
        assert(confined_boundary::receipt_public_law::indicator(|b:(Z,Tape)|pass(get(b))) =~= v);
        assert forall|i:int|0<=i<bs.len() && bs[i].1>0 implies #[trigger]v(bs[i].0)==w(bs[i].0) by{
            let b=bs[i].0;
            assert(self.bound_to(b.0,make(b),world,env,host,test));
            self.row_vote(b.0,make(b),world,env,host,test);
        }
        equal_positive(bs,v,w);
    }
}
proof fn equal_positive<X>(xs:Law<X>,f:spec_fn(X)->nat,g:spec_fn(X)->nat)
    requires forall|i:int|0<=i<xs.len() && xs[i].1>0 ==> #[trigger]f(xs[i].0)==g(xs[i].0),
    ensures expectation(xs,f)==expectation(xs,g),decreases xs.len(),
{
    if xs.len()>0{let p=xs.drop_last();
        assert forall|i:int|0<=i<p.len() && p[i].1>0 implies #[trigger]f(p[i].0)==g(p[i].0) by{assert(xs[i]==p[i]);}
        equal_positive(p,f,g);assert(xs.last()==xs[xs.len()-1]);
        if xs.last().1>0{assert(f(xs.last().0)==g(xs.last().0));}
    }
}
}
}
