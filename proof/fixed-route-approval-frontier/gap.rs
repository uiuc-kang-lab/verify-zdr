//! Public pre-submit test on the funded route and on its empty-route baseline.
use vstd::prelude::*;
use crate::{finite_oracle as law,resource_joint as game,route_shadow::{Experiment,initial},
    route_deadline::Budget, fixed_round::Account,setup,receipt_gate::Epoch,binding_monitor as mon,
    nitro_client::{Attested,Authority,Initiator},policy};

verus! {
pub struct Input {pub nonce:[u8;32],pub bytes:Seq<u8>,pub pass:bool}
pub struct Profile {pub platform:Seq<u8>,pub measurement:Seq<u8>,pub deployment:[[u8;32];4],pub root:Seq<u8>}
pub struct Witness {pub trial:setup::Trial,pub profile:Profile}

pub fn test<A:Authority,N:Initiator>(p:&mut Attested<A,N>,expected:policy::Policy,
    nonce:&[u8;32],offer:&[u8],Ghost(epochs):Ghost<Seq<Epoch>>,Ghost(archive):Ghost<mon::Archive>)
    ->(out:(bool,Ghost<Witness>))
    ensures ({let w=out.1@;let t=w.trial;
        &&& w.profile==Profile{platform:expected.platform@,measurement:expected.measurement@,
            deployment:*expected.deployment,root:A::trust_root()}
        &&& out.0==(t.approval is Some) && setup::valid::<A,N>(t) && t.nonce==*nonce && t.offer==offer@
        &&& t.epochs==epochs && t.archive==archive}),
{
    let ghost profile=Profile{platform:expected.platform@,measurement:expected.measurement@,
                              deployment:*expected.deployment,root:A::trust_root()};
    let (ok,Ghost(trial))=setup::test_offer(p,expected,nonce,offer,Ghost(epochs),Ghost(archive));
    (ok,Ghost(Witness{trial,profile}))
}

pub struct Ticket<F,M,K,T,P>{pub state:(F,M),pub initial:game::History<P>,pub draw:[u8;32],pub tape:Seq<(K,T)>,
    pub budget:Budget,pub account:Account,pub backup:Option<Witness>,pub frozen:Seq<Epoch>}
pub open spec fn pass_mass(xs:law::Law<Option<setup::Trial>>)->nat {
    law::expectation(xs,|t:Option<setup::Trial>| match t {Some(r)=>setup::accepted(r),None=>0})
}
pub type Read<P>=spec_fn(game::HostHistory<P>)->Option<Input>;
pub open spec fn yes(v:Option<Input>)->nat {if v matches Some(i) && i.pass{1}else{0}}
pub enum Reason{Contact,Archive,Verification,Unassociated,Clear}
pub open spec fn price(reason:Reason)->nat {if reason is Clear {0}else{1}}

impl<F,M,K,T,P,U,D,L> Experiment<F,M,K,T,P,U,D,L>{
    pub open spec fn observed(self,x:Ticket<F,M,K,T,P>,read:Read<P>)->nat {
        let run=self.execute(x.state,x.budget,x.account,x.initial,x.tape);
        yes(read(game::host_history(run.history)))
    }
    // No condition on subsequent service successes or unknown secret state is
    // used to compute the opportunity. Read the fallback trial on the shadow.
    pub open spec fn reason<A:Authority,N:Initiator>(self,x:Ticket<F,M,K,T,P>,policy:Profile,read:Read<P>)->Reason {
        let a=x.account;let cut=self.before(x.state,x.budget,a.remaining,a.halted,x.initial,x.tape);
        if a.live==Some(self.owner) && cut.funded {Reason::Contact} else {
            let no=self.execute(x.state,x.budget,initial(None,a.remaining,a.halted),x.initial,x.tape);
            let input=read(game::host_history(no.history));
            if yes(input)==0 {Reason::Clear} else if x.backup.is_none(){Reason::Unassociated} else {
                let w=x.backup.unwrap();let t=w.trial;let v=input.unwrap();
                if w.profile!=policy || w.profile.root!=A::trust_root() || !setup::valid::<A,N>(t)
                      || t.nonce!=x.draw || t.nonce!=v.nonce || t.offer!=v.bytes || t.approval.is_none() || t.epochs!=x.frozen {
                    Reason::Unassociated
                }else if setup::in_archive(x.frozen,t.nonce){Reason::Archive}
                else if setup::exception::<A,N>(t){Reason::Verification}else{Reason::Clear}
            }
        }
    }
    pub proof fn one<A:Authority,N:Initiator>(self,x:Ticket<F,M,K,T,P>,policy:Profile,read:Read<P>)
        ensures self.observed(x,read)<=price(self.reason::<A,N>(x,policy,read)),
    {
        let a=x.account;
        self.first_contact(x.state,x.budget,a,x.initial,x.tape);
        let f=self.before(x.state,x.budget,a.remaining,a.halted,x.initial,x.tape);
        if !(a.live==Some(self.owner) && f.funded) && self.observed(x,read)>0 && x.backup.is_some(){
            let t=x.backup.unwrap().trial;
            if setup::valid::<A,N>(t) && t.approval.is_some() && t.epochs==x.frozen{
                setup::accepted_needs_setup::<A,N>(t);
                assert(setup::matched(t)==setup::in_archive(x.frozen,t.nonce));
            }
        }
    }
    pub proof fn mass<A:Authority,N:Initiator>(self,xs:law::Law<Ticket<F,M,K,T,P>>,policy:Profile,read:Read<P>)
        ensures law::expectation(xs,|x:Ticket<F,M,K,T,P>|self.observed(x,read))
            <=law::expectation(xs,|x:Ticket<F,M,K,T,P>|price(self.reason::<A,N>(x,policy,read))),
        decreases xs.len(),
    {
        if xs.len()>0{
            self.mass::<A,N>(xs.drop_last(),policy,read);
            let (x,w)=xs.last();self.one::<A,N>(x,policy,read);
            let v=self.observed(x,read);let cap=price(self.reason::<A,N>(x,policy,read));
            assert(w*v<=w*cap) by(nonlinear_arith) requires v<=cap,w>=0;
        }
    }
    pub proof fn public_approval_gap<A:Authority,N:Initiator>(self,real_rows:law::Law<Option<setup::Trial>>,ideal:law::Law<Ticket<F,M,K,T,P>>,
        policy:Profile,read:Read<P>,floor_num:nat,floor_den:nat,eps_num:nat,eps_den:nat)
        requires law::weight(real_rows)>0,law::weight(ideal)>0,floor_den>0,eps_den>0,
            floor_num*law::weight(real_rows)<=floor_den*pass_mass(real_rows),
        ensures ({let r=law::weight(real_rows);let i=law::weight(ideal);let p=pass_mass(real_rows);
            let q=law::expectation(ideal,|x:Ticket<F,M,K,T,P>|self.observed(x,read));
            let cap=law::expectation(ideal,|x:Ticket<F,M,K,T,P>|price(self.reason::<A,N>(x,policy,read)));
            &&& floor_num*i*eps_den>floor_den*(cap*eps_den+eps_num*i) ==> p*i*eps_den>q*r*eps_den+eps_num*r*i
        }),
    {
        self.mass::<A,N>(ideal,policy,read);
        let r=law::weight(real_rows);let i=law::weight(ideal);let p=pass_mass(real_rows);
        let q=law::expectation(ideal,|x:Ticket<F,M,K,T,P>|self.observed(x,read));
        let cap=law::expectation(ideal,|x:Ticket<F,M,K,T,P>|price(self.reason::<A,N>(x,policy,read)));
        assert(floor_num*i*eps_den>floor_den*(cap*eps_den+eps_num*i) ==> p*i*eps_den>q*r*eps_den+eps_num*r*i) by(nonlinear_arith)
            requires floor_num*r<=floor_den*p,q<=cap,r>0,i>0,floor_den>0,eps_den>0;
    }
}
}
