//! Charge only actual pre-challenge matches outside the contact deadline.
use vstd::prelude::*;
use crate::{finite_oracle as law,online_distribution::expectation_bound,receipt_gate::Epoch,
    nitro_client::{Authority,Initiator},setup,route_gap::{Read,Reason,Ticket,Profile,price},route_shadow::Experiment};
verus! {
pub open spec fn atom<F,M,K,T,P>(xs:law::Law<Ticket<F,M,K,T,P>>,q:[u8;32])->nat{
    law::expectation(xs,|x:Ticket<F,M,K,T,P>| if x.draw@==q@ {1nat}else{0nat})
}
pub open spec fn hits<F,M,K,T,P>(xs:law::Law<Ticket<F,M,K,T,P>>,before:Seq<Epoch>)->nat{
    law::expectation(xs,|x:Ticket<F,M,K,T,P>| if setup::in_archive(before,x.draw){1nat}else{0nat})
}
pub proof fn fresh<F,M,K,T,P>(xs:law::Law<Ticket<F,M,K,T,P>>,before:Seq<Epoch>,limit:nat)
    requires forall|q:[u8;32]| #[trigger] atom(xs,q)<=limit,
    ensures hits(xs,before)<=before.len()*limit,
    decreases before.len(),
{
    if before.len()==0{
        assert forall|x:Ticket<F,M,K,T,P>| !(#[trigger] setup::in_archive(before,x.draw)) by {};
        law::constant(xs,|x:Ticket<F,M,K,T,P>|if setup::in_archive(before,x.draw){1nat}else{0nat},0);
    }else{
        let prior=before.drop_last();let q=before.last().challenge;
        fresh(xs,prior,limit);
        let f=|x:Ticket<F,M,K,T,P>|if setup::in_archive(before,x.draw){1nat}else{0nat};
        let g=|x:Ticket<F,M,K,T,P>|if setup::in_archive(prior,x.draw){1nat}else{0nat};
        let k=|x:Ticket<F,M,K,T,P>|if x.draw@==q@{1nat}else{0nat};
        assert forall|x:Ticket<F,M,K,T,P>| #[trigger] f(x)<=g(x)+k(x) by {
            if setup::in_archive(before,x.draw){
                let j=choose|j:int|0<=j<before.len() && #[trigger] before[j].challenge@==x.draw@;
                if j<prior.len(){assert(prior[j]==before[j]);assert(setup::in_archive(prior,x.draw));}
            }
        }
        expectation_bound(xs,f,g,k);assert(atom(xs,q)<=limit);
        assert(before.len()*limit==prior.len()*limit+limit) by(nonlinear_arith) requires before.len()==prior.len()+1;
    }
}
pub open spec fn other(r:Reason)->nat {match r {Reason::Contact|Reason::Verification|Reason::Unassociated=>1,_=>0}}
impl<F,M,K,T,P,U,D,L> Experiment<F,M,K,T,P,U,D,L>{
    proof fn residual<A:Authority,N:Initiator>(self,xs:law::Law<Ticket<F,M,K,T,P>>,p:Profile,read:Read<P>,before:Seq<Epoch>)
        requires forall|j:int|0<=j<xs.len() ==> #[trigger] xs[j].0.frozen==before,
        ensures law::expectation(xs,|x:Ticket<F,M,K,T,P>|price(self.reason::<A,N>(x,p,read)))
            <=hits(xs,before)+law::expectation(xs,|x:Ticket<F,M,K,T,P>|other(self.reason::<A,N>(x,p,read))),
        decreases xs.len(),
    {
        if xs.len()>0 {let prior=xs.drop_last();let (x,w)=xs.last();
            assert forall|j:int|0<=j<prior.len() implies #[trigger] prior[j].0.frozen==before by {assert(prior[j]==xs[j]);}
            self.residual::<A,N>(prior,p,read,before);
            assert(x.frozen==before);let r=self.reason::<A,N>(x,p,read);let ht=if setup::in_archive(before,x.draw){1nat}else{0nat};
            match r{Reason::Archive=>{assert(ht==1);},_=>{}}
            assert(w*price(r)<=w*ht+w*other(r)) by(nonlinear_arith) requires price(r)<=ht+other(r),w>=0;
        }
    }
    pub proof fn calibrated<A:Authority,N:Initiator>(self,xs:law::Law<Ticket<F,M,K,T,P>>,p:Profile,read:Read<P>,before:Seq<Epoch>,limit:nat)
        requires forall|j:int|0<=j<xs.len() ==> #[trigger] xs[j].0.frozen==before,
            forall|q:[u8;32]| #[trigger] atom(xs,q)<=limit,
        ensures law::expectation(xs,|x:Ticket<F,M,K,T,P>|self.observed(x,read))<=before.len()*limit
            +law::expectation(xs,|x:Ticket<F,M,K,T,P>|other(self.reason::<A,N>(x,p,read))),
    {
        self.mass::<A,N>(xs,p,read);self.residual::<A,N>(xs,p,read,before);fresh(xs,before,limit);
    }
}
}
