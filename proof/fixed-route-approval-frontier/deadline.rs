//! Admission is decided from the same public quote in both experiments.
use crate::{composition::{Handler,Transport},effects::Io,issuer::Issuer,nitro_client::{Authority,Initiator},
    noise_nk::Primitives,responder_book::Cap,fixed_route::{Route,Action,Outcome},
    fixed_round::{self as gate,Account,Kind},transparent_driver::{Policy,End,Stage}};
use vstd::prelude::*;

verus! {
#[derive(Clone,Copy)]
pub struct Budget { pub left:[u64;8] }
pub open spec fn fits(b:Budget,q:[u64;8])->bool {
    forall|i:int| 0<=i<8 ==> #[trigger] q@[i]<=b.left@[i]
}
pub open spec fn debit(b:Budget,q:[u64;8])->Budget {
    let d=|i:int| (b.left@[i]-q@[i]) as u64;
    Budget{left:[d(0),d(1),d(2),d(3),d(4),d(5),d(6),d(7)]}
}
impl Budget {
    pub fn reserve(&mut self,quote:&[u64;8])->(ok:bool)
        ensures ok==fits(*old(self),*quote),
            *final(self)==if ok{debit(*old(self),*quote)}else{*old(self)},
    {
        let mut i=0usize;
        while i<8 invariant i<=8,*self==*old(self),
            forall|j:int| 0<=j<i ==> #[trigger] quote@[j]<=self.left@[j], decreases 8-i,
        {if quote[i]>self.left[i]{return false;} i+=1;}
        i=0;
        while i<8 invariant i<=8,fits(*old(self),*quote),
            forall|j:int| 0<=j<8 ==> #[trigger] self.left@[j]==
                (if j<i{(old(self).left@[j]-quote@[j]) as u64}else{old(self).left@[j]}), decreases 8-i,
        {self.left[i]-=quote[i];i+=1;}
        assert(self.left@ =~= debit(*old(self),*quote).left@) by {
            assert forall|j:int| 0<=j<8 implies #[trigger] self.left@[j]==debit(*old(self),*quote).left@[j] by {
                assert(j==0 || j==1 || j==2 || j==3 || j==4 || j==5 || j==6 || j==7);
            }
        }
        proof {vstd::array::axiom_array_ext_equal(self.left,debit(*old(self),*quote).left);
               assert(self.left =~= debit(*old(self),*quote).left);}
        true
    }
}
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Choice{Wait,Stop,Forward}
pub open spec fn action(owner:usize,c:Choice)->Action{
    match c{Choice::Wait=>Action::Wait,Choice::Stop=>Action::Stop,Choice::Forward=>Action::Forward(owner)}
}
pub enum Result{BudgetStop,Returned(Outcome)}
fn dispatch<P:Primitives,J:Issuer,A:Authority,N:Initiator,I:Io,H:Handler,W:Policy>(
    route:&mut Route<Cap<P,J,A,N,I,H>>,budget:&mut Budget,quote:&[u64;8],owner:usize,c:Choice,policy:&mut W)
    ->(result:Result)
    requires old(route).valid(),
    ensures final(route).valid(),
        (result is BudgetStop)==!fits(*old(budget),*quote),
        result is BudgetStop ==> *final(route)==*old(route) && *final(budget)==*old(budget) && *final(policy)==*old(policy),
        result matches Result::Returned(o) ==> {
            let prior=gate::snapshot(*old(route));let a=action(owner,c);
            &&& *final(budget)==debit(*old(budget),*quote)
            &&& gate::snapshot(*final(route))==gate::next(prior,a)
            &&& gate::classify(o)==gate::kind(prior,a)
            &&& o is Service ==> old(route).original().is_some() && old(route).original().unwrap().owner()==owner
            &&& !(o is Service) ==> final(policy).calls()==old(policy).calls()
            &&& o is Service ==> ({let e=o->Service_0;let t=old(route).original().unwrap();
                &&& final(policy).calls()==old(policy).calls()+crate::transparent_driver::plan(e,owner)
                &&& exists|closed:crate::bridge::Closed<I,H>,w:Option<crate::transparent_driver::Witness<P,H,N>>|
                    #[trigger] crate::route_contract::terminal(t,e,closed,w)})
        },
    {
        if !budget.reserve(quote){return Result::BudgetStop;}
        let selected=match c{Choice::Wait=>Action::Wait,Choice::Stop=>Action::Stop,Choice::Forward=>Action::Forward(owner)};
        Result::Returned(route.step(selected,policy))
    }

// The public caller cannot replace the mounted route or give it a new owner or
// fresh budget. A refused reservation closes the whole controller permanently.
pub struct Fixed<T:crate::responder_book::Endpoint>{owner:usize,route:Route<T>,budget:Budget,closed:bool}
impl<T:crate::responder_book::Endpoint> Fixed<T>{
    pub closed spec fn port(&self)->Route<T>{self.route}
    pub closed spec fn account(&self)->Budget{self.budget}
    pub closed spec fn owner(&self)->usize{self.owner}
    pub closed spec fn closed(&self)->bool{self.closed}
    pub fn mount(owner:usize,route:Route<T>,budget:Budget)->(out:Self)
        ensures out.owner()==owner,out.port()==route,out.account()==budget,!out.closed(),
    {Self{owner,route,budget,closed:false}}
    pub fn remaining(&self)->(b:[u64;8]) ensures b==self.account().left,{self.budget.left}
}
impl<P:Primitives,J:Issuer,A:Authority,N:Initiator,I:Io,H:Handler> Fixed<Cap<P,J,A,N,I,H>>{
    pub fn step<W:Policy>(&mut self,quote:&[u64;8],c:Choice,policy:&mut W)->(out:Result)
        requires old(self).port().valid(),
        ensures final(self).port().valid(),final(self).owner()==old(self).owner(),
            final(self).closed()==(old(self).closed() || !fits(old(self).account(),*quote)),
            (out is BudgetStop)==final(self).closed(),
            out is BudgetStop ==> final(self).port()==old(self).port() && final(self).account()==old(self).account()
                && *final(policy)==*old(policy),
            out matches Result::Returned(o) ==> ({let a=action(old(self).owner(),c);let r=old(self).port();
                &&& final(self).account()==debit(old(self).account(),*quote)
                &&& gate::snapshot(final(self).port())==gate::next(gate::snapshot(r),a)
                &&& gate::classify(o)==gate::kind(gate::snapshot(r),a)
                &&& o is Service ==> (r.original().is_some() && r.original().unwrap().owner()==old(self).owner()
                    && exists|closed:crate::bridge::Closed<I,H>,w:Option<crate::transparent_driver::Witness<P,H,N>>|
                        #[trigger] crate::route_contract::terminal(r.original().unwrap(),o->Service_0,closed,w))
            }),
    {
        if self.closed{return Result::BudgetStop;}
        let r=dispatch(&mut self.route,&mut self.budget,quote,self.owner,c,policy);
        if matches!(r,Result::BudgetStop){self.closed=true;}
        r
    }
}

// The public Boolean alone cannot select a continuing worker. A returned
// matched service and its independently approved first flight identify one.
pub proof fn approved_same_key<P:Primitives,J:Issuer,A:Authority,N:Initiator,I:Io,H:Handler>(
    mounted:Cap<P,J,A,N,I,H>,closed:crate::bridge::Closed<I,H>,w:crate::transparent_driver::Witness<P,H,N>,
    expected:crate::policy::Policy,accepted:crate::client::Accepted<N::Handshake>)
    requires crate::route_contract::terminal(mounted,End::Matched,closed,Some(w)),
        crate::client::accepted::<crate::bridge::Peer<A,N>>(expected,w.offer.bytes(),&w.offer.draw(),
            accepted,w.call.live.channel().transcript()[0]),
    ensures accepted.session()==w.call.live.channel().session(),
        accepted.session().key==w.offer.returned().issue.offered.claim.key,
        accepted.first()==w.call.live.channel().transcript()[0],w.call.live.returned()==w.offer.returned(),
        w.call.before==mounted.handler() && w.call.after==closed.handler() && w.call.authentic(),
{crate::bridge::independent_approval::<P,J,A,N>(w.offer,w.call.live,expected,accepted);}
}
