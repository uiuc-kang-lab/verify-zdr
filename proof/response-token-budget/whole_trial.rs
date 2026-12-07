//! Full game ballots on the two actual word samplers, with explicit charges for projection.
use super::{horizon as trial_horizon,sampler,sums,trial_ballot,weighted_trials};
use crate::{adaptive_law as law,causal_coin_tree,fair_word::fair_horizon,
    horizon,prefix_horizon as prefix,round_law::Row,tape_law as tape};
use crate::original_game::{self as game,shared_bit,trial_sampling as sampling};
use confined_boundary::finite_oracle::{self as measure,expectation,weight,Law};
use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(S)]
pub ghost struct Arm<S> {
    pub tickets:law::Tickets<S,Row>, pub initial:S, pub missing:law::Missing<S,Row>,
}
#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(R)]
pub ghost struct Response<L,R> {
    pub left:Arm<L>, pub right:Arm<R>, pub history:Seq<Row>,
    pub stop:law::Test<Row>, pub test:law::Test<Row>,
    pub wire:spec_fn(nat)->nat, pub other:spec_fn(nat)->nat,
}

impl<S> Arm<S> {
    pub open spec fn projected(self,h:Seq<Row>,stop:law::Test<Row>,test:law::Test<Row>)->tape::Ballot {
        |t:tape::Tape|tape::run(self.tickets,self.initial,h,stop,test,self.missing,t)
    }
    pub open spec fn complete(self)->bool {
        forall|s:S,h:Seq<Row>| #[trigger] (self.tickets)(s,h).len()==65536
    }
}

impl<L,R> Response<L,R> {
    pub open spec fn valid(self,d:nat)->bool {
        &&& self.left.complete() && self.right.complete()
        &&& forall|k:nat|0<k<=d ==> #[trigger] (self.wire)(k)<=65536
        &&& prefix::certified(prefix::couple(self.left.tickets,self.right.tickets),self.left.initial,
            self.right.initial,self.history,self.stop,65536,self.wire,self.other,d)
    }
    pub open spec fn lost(self,d:nat)->nat {
        (law::volume(65536,d)-horizon::product(prefix::keep(self.wire,self.other),d)) as nat
    }
}

pub open spec fn full<S,P,U,A>(world:game::World<S,nat,P,U,A>)->spec_fn(game::Trial<S,nat,P,U,A>)->bool {
    |t:game::Trial<S,nat,P,U,A>|(t.test)(game::run(world,t.env,t.host,t.state,Seq::empty(),t.tape))
}

pub open spec fn mismatch(f:tape::Ballot,g:tape::Ballot,d:nat)->nat {
    tape::tally(65536,d,|t:tape::Tape|f(t)!=g(t))
}

// A finite measure may repeat setups and may contain zero-weight rows.
pub(super) proof fn integrate<X>(xs:Law<X>,a:spec_fn(X)->nat,b:spec_fn(X)->nat,c:spec_fn(X)->nat)
    requires forall|i:int|0<=i<xs.len() && (#[trigger] xs[i]).1>0 ==>
        a(xs[i].0)<=b(xs[i].0)+c(xs[i].0) && b(xs[i].0)<=a(xs[i].0)+c(xs[i].0),
    ensures expectation(xs,a)<=expectation(xs,b)+expectation(xs,c),
        expectation(xs,b)<=expectation(xs,a)+expectation(xs,c),
    decreases xs.len(),
{
    reveal(expectation);
    if xs.len()>0 {
        let prev=xs.drop_last();let (x,w)=xs.last();
        assert forall|i:int|0<=i<prev.len() && (#[trigger] prev[i]).1>0 implies
            a(prev[i].0)<=b(prev[i].0)+c(prev[i].0) && b(prev[i].0)<=a(prev[i].0)+c(prev[i].0) by {assert(prev[i]==xs[i]);}
        integrate(prev,a,b,c);
        assert(xs.last()==xs[xs.len()-1]);
        assert(expectation(xs,a)==expectation(prev,a)+w*a(x));
        assert(expectation(xs,b)==expectation(prev,b)+w*b(x));
        assert(expectation(xs,c)==expectation(prev,c)+w*c(x));
        if w>0 {
            assert(w*a(x)<=w*b(x)+w*c(x) && w*b(x)<=w*a(x)+w*c(x)) by(nonlinear_arith)
                requires a(x)<=b(x)+c(x),b(x)<=a(x)+c(x);
        } else {
            assert(w*a(x)==0 && w*b(x)==0 && w*c(x)==0) by(nonlinear_arith) requires w==0;
        }
    }
}

/// The same tape is used only to charge an exterior discrepancy within one arm.
proof fn projection_cost(f:tape::Ballot,g:tape::Ballot,d:nat)
    ensures tape::tally(65536,d,f)<=tape::tally(65536,d,g)+mismatch(f,g,d),
        tape::tally(65536,d,g)<=tape::tally(65536,d,f)+mismatch(f,g,d),
{
    let p=Seq::<bool>::empty();
    let diff=|t:tape::Tape|f(t)!=g(t);
    let a=fair_horizon::score(p,d,f);let b=fair_horizon::score(p,d,g);let c=fair_horizon::score(p,d,diff);
    let xs=causal_coin_tree::fair(16*d);
    assert forall|i:int|0<=i<xs.len() && (#[trigger] xs[i]).1>0 implies
        a(xs[i].0)<=b(xs[i].0)+c(xs[i].0) && b(xs[i].0)<=a(xs[i].0)+c(xs[i].0) by {
        let t=fair_horizon::words(xs[i].0.skip(0),d);
        if f(t)!=g(t) {}
    }
    integrate(xs,a,b,c);
    fair_horizon::marginal(p,d,f);fair_horizon::marginal(p,d,g);fair_horizon::marginal(p,d,diff);
}

pub open spec fn charges<L,R>(f:tape::Ballot,g:tape::Ballot,o:Response<L,R>,d:nat)->(nat,nat,nat) {
    (mismatch(f,o.left.projected(o.history,o.stop,o.test),d), o.lost(d),
     mismatch(g,o.right.projected(o.history,o.stop,o.test),d))
}

// The first and third terms use the full world and projected world's actual
// Boolean decisions, including any early stopping or unresolved return.
pub proof fn fixed<L,R>(f:tape::Ballot,g:tape::Ballot,o:Response<L,R>,d:nat)
    requires o.valid(d),
    ensures ({
        let (left,middle,right)=charges(f,g,o,d);let a=tape::tally(65536,d,f);let b=tape::tally(65536,d,g);
        &&& a<=b+left+middle+right && b<=a+left+middle+right
    }),
{
    prefix::stopped_tapes(o.left.tickets,o.right.tickets,o.left.initial,o.right.initial,o.history,
        o.stop,o.test,o.left.missing,o.right.missing,65536,o.wire,o.other,d);
    projection_cost(f,o.left.projected(o.history,o.stop,o.test),d);
    projection_cost(g,o.right.projected(o.history,o.stop,o.test),d);
}

proof fn marginal<Z,S,P,U,A>(world:game::World<S,nat,P,U,A>,initial:spec_fn(Z)->S,
    obs:sampling::Observer<Z,P,U,A>,setup:Law<Z>,d:nat)
    ensures ({
        let trials=sampling::trials(sampler(initial),obs,trial_horizon(d),setup);
        &&& shared_bit::accepts(world,trials)==expectation(setup,
            |z:Z|tape::tally(65536,d,trial_ballot(initial,obs,z,full(world))))
        &&& weight(trials)==weight(setup)*law::volume(65536,d)
    }),
{
    let trials=sampling::trials(sampler(initial),obs,trial_horizon(d),setup);
    let b=full(world);let count=|t:game::Trial<S,nat,P,U,A>|if b(t){1nat}else{0nat};
    assert(count =~= (|t:game::Trial<S,nat,P,U,A>|game::bit(world,t)));
    sums(trials,count);weighted_trials(initial,obs,setup,b,d);

    let yes=|_:game::Trial<S,nat,P,U,A>|true;
    let count_all=|t:game::Trial<S,nat,P,U,A>|if yes(t){1nat}else{0nat};
    let all=|z:Z|tape::tally(65536,d,trial_ballot(initial,obs,z,yes));
    assert forall|z:Z| #[trigger] all(z)==law::volume(65536,d) by {
        assert(trial_ballot(initial,obs,z,yes) =~= (|_:tape::Tape|true));
        let p=Seq::<bool>::empty();fair_horizon::normalization(p,d);fair_horizon::marginal(p,d,|_:tape::Tape|true);
    }
    weighted_trials(initial,obs,setup,yes,d);
    measure::constant(trials,count_all,1);measure::constant(setup,all,law::volume(65536,d));
}

pub open spec fn expense<Z,L,R>(f:spec_fn(Z)->tape::Ballot,g:spec_fn(Z)->tape::Ballot,
    o:spec_fn(Z)->Response<L,R>,d:nat)->spec_fn(Z)->nat
{
    |z:Z|{let (left,middle,right)=charges(f(z),g(z),o(z),d);left+middle+right}
}

/// Compare actual accepts on the two word-sampled games at one common setup
/// law and observer. Charges are weighted by their own setup multiplicities.
pub proof fn acceptance<Z,S,T,L,R,P,U,A>(source:game::World<S,nat,P,U,A>,ideal:game::World<T,nat,P,U,A>,
    left:spec_fn(Z)->S,right:spec_fn(Z)->T,obs:sampling::Observer<Z,P,U,A>,setup:Law<Z>,
    o:spec_fn(Z)->Response<L,R>,d:nat)
    requires forall|i:int|0<=i<setup.len() && (#[trigger] setup[i]).1>0 ==> o(setup[i].0).valid(d),
    ensures ({
        let xs=sampling::trials(sampler(left),obs,trial_horizon(d),setup);
        let ys=sampling::trials(sampler(right),obs,trial_horizon(d),setup);
        let a=shared_bit::accepts(source,xs);let b=shared_bit::accepts(ideal,ys);
        let f=|z:Z|trial_ballot(left,obs,z,full(source));
        let g=|z:Z|trial_ballot(right,obs,z,full(ideal));
        let cost=expectation(setup,expense(f,g,o,d));
        &&& weight(xs)==weight(ys) && weight(xs)==weight(setup)*law::volume(65536,d)
        &&& a<=b+cost && b<=a+cost
    }),
{
    marginal(source,left,obs,setup,d);marginal(ideal,right,obs,setup,d);
    let f=|z:Z|trial_ballot(left,obs,z,full(source));
    let g=|z:Z|trial_ballot(right,obs,z,full(ideal));
    let a=|z:Z|tape::tally(65536,d,f(z));let b=|z:Z|tape::tally(65536,d,g(z));let c=expense(f,g,o,d);
    assert forall|i:int|0<=i<setup.len() && (#[trigger] setup[i]).1>0 implies
        a(setup[i].0)<=b(setup[i].0)+c(setup[i].0) && b(setup[i].0)<=a(setup[i].0)+c(setup[i].0) by {
        let z=setup[i].0;fixed(f(z),g(z),o(z),d);
    }
    integrate(setup,a,b,c);
    assert(a =~= (|z:Z|tape::tally(65536,d,trial_ballot(left,obs,z,full(source)))));
    assert(b =~= (|z:Z|tape::tally(65536,d,trial_ballot(right,obs,z,full(ideal)))));
    assert(shared_bit::accepts(source,sampling::trials(sampler(left),obs,trial_horizon(d),setup))==expectation(setup,a));
    assert(shared_bit::accepts(ideal,sampling::trials(sampler(right),obs,trial_horizon(d),setup))==expectation(setup,b));
}
}
