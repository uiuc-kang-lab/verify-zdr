// Both event families are measured on the same positively weighted live prefixes.
pub mod joint_bound {
use super::*;
use causal_coin_tree::{Tape,fair,fair_support};
use header_round::{Policy,PublicKey,Visible};
use public_groups::{Hidden,Layer,Picker};
use public_groups::robust::{Allowance,Lower};
use round_loss::{Arm,Budget};
use trial_sampling::{Horizon,pairs,trials};
use confined_boundary::receipt_channel_hybrid::guess;

verus! {
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(A)]
pub enum Calibration<M,A>{
    Excess(Allowance<M,A>),
    Coverage(Lower<M,A>,Allowance<M,A>),
}

#[verifier::reject_recursive_types(Z)]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(A)]
pub struct Plan<Z,S,R,C,T,M,U,A>{
    pub arm:Arm<Z,S,R,C,T,Visible<M>,U,A>,
    pub pick:Picker<Z>,
    pub offers:spec_fn(nat)->Policy<M,A>,
    pub keys:spec_fn(nat)->Seq<PublicKey<M,A>>,
    pub calibration:spec_fn(nat)->Calibration<M,A>,
    pub callbacks:callback_loss::Schedule<Z>,
    pub digest:callback_loss::Hash,
    pub timing_only:spec_fn(nat)->bool,
}

proof fn positive_expectation<X>(rows:Law<X>,f:spec_fn(X)->nat,g:spec_fn(X)->nat)
    requires forall|i:int|0<=i<rows.len() && rows[i].1>0 ==> #[trigger]f(rows[i].0)==g(rows[i].0),
    ensures expectation(rows,f)==expectation(rows,g),
    decreases rows.len(),
{
    if rows.len()>0{
        let p=rows.drop_last();
        assert forall|i:int|0<=i<p.len() && p[i].1>0 implies #[trigger]f(p[i].0)==g(p[i].0) by {assert(p[i]==rows[i]);}
        positive_expectation(p,f,g);
        assert(rows.last()==rows[rows.len()-1]);
        if rows.last().1>0{assert(f(rows.last().0)==g(rows.last().0));}
    }
}

impl<Z,S,R,C,T,M,U,A> Plan<Z,S,R,C,T,M,U,A>{
    pub open spec fn layer(self,k:nat)->Layer<Z,S,R,C,T,M,U,A>{
        Layer{arm:self.arm,round:k,pick:self.pick,policy:(self.offers)(k)}
    }
    pub open spec fn exact(self)->Budget<Z>{self.layer(0).budget()}
    pub open spec fn error(self,k:nat)->Allowance<M,A>{
        let l=self.layer(k);
        match (self.calibration)(k){
            Calibration::Excess(e)=>e,
            Calibration::Coverage(known,totals)=>|g:PublicKey<M,A>|l.covered_allowance(g,known,totals),
        }
    }
    pub open spec fn ready(self,setup:Law<Z>,k:nat)->bool{
        let l=self.layer(k);let rows=l.history(setup);let keys=(self.keys)(k);
        &&& match (self.calibration)(k) {
            Calibration::Excess(e)=>l.certified(rows,keys,e),
            Calibration::Coverage(known,totals)=>l.lower_keys(rows,keys,known,totals),
        }
        &&& forall|i:int| 0<=i<rows.len() && (#[trigger]rows[i]).1>0 && l.active(rows[i].0) ==> {
            let (z,p)=rows[i].0;let loc=callback_loss::Local{arm:self.arm,z,k,past:p};let cases=(self.callbacks)(z,k,p);
            &&& loc.valid(cases,self.digest)
            &&& (self.timing_only)(k) ==> loc.comparable(cases)
        }
    }
    pub open spec fn local_private(self,k:nat,x:Hidden<Z>)->nat{
        let (z,p)=x;let loc=callback_loss::Local{arm:self.arm,z,k,past:p};let cases=(self.callbacks)(z,k,p);
        if !self.layer(k).active(x){0nat}
        else if (self.timing_only)(k){loc.unilateral(cases)}else{loc.total(cases)}
    }
    pub open spec fn private_mass(self,setup:Law<Z>,k:nat)->nat{
        expectation(self.layer(k).history(setup),|x:Hidden<Z>|self.local_private(k,x))
    }
    pub open spec fn public_cap(self,setup:Law<Z>,k:nat)->nat{
        let l=self.layer(k);
        l.with_fallback(l.history(setup),(self.keys)(k),Difference::Public,self.error(k))
    }
    pub open spec fn limit(self,setup:Law<Z>,n:nat)->nat decreases n {
        if n==0 {0nat} else {
            let k=(n-1) as nat;
            weight(fair(self.arm.width))*self.limit(setup,k)+self.public_cap(setup,k)+self.private_mass(setup,k)
        }
    }
    pub open spec fn within(self,setup:Law<Z>,n:nat)->nat{
        let a=self.arm;let h=Horizon{rounds:n,bits_per_round:a.width};
        shared_bit::loss(a.left,a.right,pairs(a.source,a.game,a.observer,a.mask,h,setup))
    }
    pub proof fn round(self,setup:Law<Z>,k:nat)
        requires self.ready(setup,k),
        ensures self.arm.total(self.exact(),setup,k+1)<=weight(fair(self.arm.width))*self.arm.total(self.exact(),setup,k)
            +self.public_cap(setup,k)+self.private_mass(setup,k),
            self.arm.supported(self.exact(),setup,k+1),
            self.within(setup,k+1)<=self.arm.total(self.exact(),setup,k+1),
            self.layer(k).increment(setup,Seq::empty(),Difference::Private)==self.private_mass(setup,k),
    {
        let l=self.layer(k);let rows=l.history(setup);let keys=(self.keys)(k);let empty=Seq::<PublicKey<M,A>>::empty();
        assert(l.budget() =~= self.exact());
        if let Calibration::Coverage(known,totals)=(self.calibration)(k){
            l.covered_groups(rows,keys,known,totals);
        }
        l.robust_keys(rows,keys,Difference::Public,self.error(k));
        assert(l.table_ok(rows,empty));
        l.application_cost(setup,empty);
        public_groups::ticket_lengths(setup,k*self.arm.width);
        let f=|x:Hidden<Z>|if empty.contains(l.local(x).key()){0nat}else{l.contribution(x,Difference::Private)};
        let g=|x:Hidden<Z>|self.local_private(k,x);
        assert forall|i:int|0<=i<rows.len() && rows[i].1>0 implies #[trigger]f(rows[i].0)==g(rows[i].0) by {
            let x=rows[i].0;
            if l.active(x) {
                let loc=callback_loss::Local{arm:self.arm,z:x.0,k,past:x.1};
                let cases=(self.callbacks)(x.0,k,x.1);
                assert(x.1.len()==k*self.arm.width);assert(loc.active());
                assert(loc.valid(cases,self.digest));
                if (self.timing_only)(k){loc.availability(cases,self.digest);}
                else{loc.local_budget(cases,self.digest);}
            }
        }
        positive_expectation(rows,f,g);
    }
    pub proof fn horizon(self,setup:Law<Z>,n:nat)
        requires forall|k:nat| k<n ==> #[trigger]self.ready(setup,k),
        ensures self.arm.total(self.exact(),setup,n)<=self.limit(setup,n),
            self.within(setup,n)<=self.limit(setup,n),
            self.arm.supported(self.exact(),setup,n),
        decreases n,
    {
        let a=self.arm;let exact=self.exact();
        if n==0 {
            let f=|z:Z|a.cap(exact,z,0,Difference::Public)+a.cap(exact,z,0,Difference::Private);
            finite_oracle::constant(setup,f,0);
            assert forall|i:int|0<=i<setup.len() && setup[i].1>0 implies
                #[trigger]a.covers(exact,setup[i].0,0,Difference::Public) && a.covers(exact,setup[i].0,0,Difference::Private) by {};
            assert(a.supported(exact,setup,0));a.local_loss(exact,setup,0);
        } else {
            let k=(n-1) as nat;
            self.horizon(setup,k);self.round(setup,k);
            let m=weight(fair(a.width));
            assert(m*a.total(exact,setup,k)<=m*self.limit(setup,k)) by(nonlinear_arith)
                requires a.total(exact,setup,k)<=self.limit(setup,k);
        }
    }
}

proof fn accepts_bounded<S,C,P,U,A>(world:World<S,C,P,U,A>,rows:Law<Trial<S,C,P,U,A>>)
    ensures shared_bit::accepts(world,rows)<=weight(rows),
    decreases rows.len(),
{
    let f=|x:Trial<S,C,P,U,A>|bit(world,x);
    assert(shared_bit::accepts(world,rows)==expectation(rows,f));
    if rows.len()>0 {
        let prior=rows.drop_last();let (t,m)=rows.last();
        accepts_bounded(world,prior);
        assert(shared_bit::accepts(world,prior)==expectation(prior,f));
        assert(expectation(rows,f)==expectation(prior,f)+m*f(t));
        assert(f(t)==0 || f(t)==1);
        if f(t)==1 {assert(m*f(t)==m);}else{assert(m*f(t)==0);}
        assert(weight(rows)==weight(prior)+m);
    }
}

// The real/dummy oracle choice persists for the entire game. Both within-arm
// couplings are against the same game sampler and the same observer.
pub proof fn application<Z,S,R,C,T,M,U,A,D,B,Q,G,K,O,F>(
    left:Plan<Z,S,(M,G),C,(D,K),F,U,A>,right:Plan<Z,R,(M,G),T,(D,K),F,U,A>,
    prepare:shared_bit::Prepare<M,U,A,D,B,Q>,finish:shared_bit::Finish<B,O,M,Visible<F>>,
    real_oracle:shared_bit::Oracle<G,Q,K,O>,dummy_oracle:shared_bit::Oracle<G,Q,K,O>,
    setup:Law<Z>,n:nat,eps:nat,
)
    requires weight(setup)>0,
        left.arm.width==right.arm.width,left.arm.observer==right.arm.observer,left.arm.game==right.arm.game,
        left.arm.right==shared_bit::driver(prepare,finish,real_oracle),right.arm.right==shared_bit::driver(prepare,finish,dummy_oracle),
        forall|k:nat| k<n ==> #[trigger]left.ready(setup,k),
        forall|k:nat| k<n ==> #[trigger]right.ready(setup,k),
        ({
            let a=left.arm;let common=trials(a.game,a.observer,Horizon{rounds:n,bits_per_round:a.width},setup);
            let x=shared_bit::accepts(a.right,common);let y=shared_bit::accepts(right.arm.right,common);let w=weight(common);
            &&& guess(x,y,w)<=guess(y,x,w)+2*eps && guess(y,x,w)<=guess(x,y,w)+2*eps
        }),
    ensures ({
        let a=left.arm;let b=right.arm;let h=Horizon{rounds:n,bits_per_round:a.width};
        let live=trials(a.source,a.observer,h,setup);let ideal=trials(b.source,b.observer,h,setup);
        let x=shared_bit::accepts(a.left,live);let y=shared_bit::accepts(b.left,ideal);
        let w=weight(live);let cost=left.limit(setup,n)+eps+right.limit(setup,n);
        &&& w==weight(ideal) && w==weight(setup)*finite_oracle::power(2,h.bits()) && w>0
        &&& x<=y+cost && y<=x+cost
        &&& guess(x,y,w)<=w+cost && guess(y,x,w)<=w+cost
    }),
{
    left.horizon(setup,n);right.horizon(setup,n);
    let a=left.arm;let b=right.arm;let h=Horizon{rounds:n,bits_per_round:a.width};
    trial_sampling::sampled_application_bound(a.left,b.left,prepare,finish,real_oracle,dummy_oracle,a.observer,
        a.source,b.source,a.game,a.mask,b.mask,setup,h,eps);
    fair_support(h.bits());
    accepts_bounded(a.left,trials(a.source,a.observer,h,setup));accepts_bounded(b.left,trials(b.source,b.observer,h,setup));
}
}
}
