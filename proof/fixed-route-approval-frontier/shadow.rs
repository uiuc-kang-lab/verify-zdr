//! The contact deadline is computed without executing the protected publisher.
use vstd::prelude::*;
use crate::{fixed_round as route,resource_joint as game,route_deadline::{self as meter,Budget,Choice}};

verus! {
pub struct Command {pub choice:Choice,pub price:[u64;8]}
#[verifier::reject_recursive_types(F)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(D)]
#[verifier::reject_recursive_types(L)]
pub struct Experiment<F,M,K,T,P,U,D,L> {
    pub owner:usize,
    pub propose:game::Propose<M,Command,T,D>,
    pub functionality:game::Functionality<F,U,Command,D,K,L>,
    pub fallback:game::Publish<M,Command,D,L,T,P>,
    pub service:game::Publish<M,Command,D,L,T,P>,
    pub environment:game::Env<P,U>,pub host:game::Host<P,Command>,
}
pub struct End<P> {pub history:game::History<P>,pub first:Option<nat>,pub budget:Budget,pub exhausted:bool}
pub struct Deadline<P>{pub prefix:game::History<P>,pub funded:bool}

pub open spec fn initial(live:Option<usize>,credits:nat,halted:bool)->route::Account{
    route::Account{live,remaining:credits,halted,entered:0}
}
impl<F,M,K,T,P,U,D,L> Experiment<F,M,K,T,P,U,D,L>{
    // Both branches use the original game::ideal. The two publishers receive
    // the public release. Neither is given the private request or delivery.
    pub open spec fn world(self,enter:bool)->game::World<(F,M),(K,T),P,U,Command>{
        game::ideal(self.propose,self.functionality,if enter{self.service}else{self.fallback})
    }
    pub open spec fn execute(self,s:(F,M),b:Budget,a:route::Account,h:game::History<P>,tape:Seq<(K,T)>)->End<P>
        decreases tape.len(),
    {
        if tape.len()==0 || (self.environment)(h).is_none(){End{history:h,first:None,budget:b,exhausted:false}}
        else {
            let inpt=(self.environment)(h).unwrap(); let cmd=(self.host)(game::host_history(h),inpt.1);
            if !meter::fits(b,cmd.price){End{history:h,first:None,budget:b,exhausted:true}} else {
                let target=meter::action(self.owner,cmd.choice);let enter=route::kind(a,target) is Enter;
                let (next,row)=game::advance(self.world(enter),self.host,s,h,inpt,tape[0]);
                let later=self.execute(next,meter::debit(b,cmd.price),route::next(a,target),h.push(row),tape.skip(1));
                End{first:if enter{Some(h.len())}else{later.first},..later}
            }
        }
    }
    // No mounted owner, protected reply or service-publisher argument is read
    // here. The cut is before executing the first eligible contacted round.
    pub open spec fn before(self,s:(F,M),b:Budget,credits:nat,halted:bool,h:game::History<P>,tape:Seq<(K,T)>)->Deadline<P>
        decreases tape.len(),
    {
        if tape.len()==0 || (self.environment)(h).is_none(){Deadline{prefix:h,funded:false}}
        else {
            let inpt=(self.environment)(h).unwrap(); let cmd=(self.host)(game::host_history(h),inpt.1);
            if !meter::fits(b,cmd.price){Deadline{prefix:h,funded:false}}
            else if !halted && credits>0 && cmd.choice is Forward {Deadline{prefix:h,funded:true}}
            else {
                let (next,row)=game::advance(self.world(false),self.host,s,h,inpt,tape[0]);
                self.before(next,meter::debit(b,cmd.price),credits,halted || cmd.choice is Stop,h.push(row),tape.skip(1))
            }
        }
    }
    proof fn extends(self,s:(F,M),b:Budget,a:route::Account,h:game::History<P>,tape:Seq<(K,T)>)
        ensures h.is_prefix_of(self.execute(s,b,a,h,tape).history), decreases tape.len(),
    {
        if tape.len()>0 && (self.environment)(h).is_some(){
            let u=(self.environment)(h).unwrap();let c=(self.host)(game::host_history(h),u.1);
            if meter::fits(b,c.price){let x=meter::action(self.owner,c.choice);let e=route::kind(a,x) is Enter;
                let (n,row)=game::advance(self.world(e),self.host,s,h,u,tape[0]);
                self.extends(n,meter::debit(b,c.price),route::next(a,x),h.push(row),tape.skip(1));
                assert(h.is_prefix_of(h.push(row)));
            }
        }
    }
    // Even after any number of refusals at the same public name, a missing
    // or other-owner protected object cannot be turned into a matching one.
    pub proof fn unavailable(self,s:(F,M),b:Budget,a:route::Account,z:route::Account,h:game::History<P>,tape:Seq<(K,T)>)
        requires a.live!=Some(self.owner),z.live!=Some(self.owner),a.remaining==z.remaining,a.halted==z.halted,
        ensures self.execute(s,b,a,h,tape)==self.execute(s,b,z,h,tape),self.execute(s,b,a,h,tape).first.is_none(),
        decreases tape.len(),
    {
        if tape.len()>0 && (self.environment)(h).is_some(){
            let u=(self.environment)(h).unwrap();let c=(self.host)(game::host_history(h),u.1);
            if meter::fits(b,c.price){let x=meter::action(self.owner,c.choice);
                let (n,row)=game::advance(self.world(false),self.host,s,h,u,tape[0]);
                match c.choice{Choice::Wait=>{},Choice::Stop=>{},Choice::Forward=>{}}
                self.unavailable(n,meter::debit(b,c.price),route::next(a,x),route::next(z,x),h.push(row),tape.skip(1));
            }
        }
    }
    pub proof fn first_contact(self,s:(F,M),b:Budget,a:route::Account,h:game::History<P>,tape:Seq<(K,T)>)
        ensures ({let z=initial(None,a.remaining,a.halted);let run=self.execute(s,b,a,h,tape);
            let shadow=self.execute(s,b,z,h,tape);let cut=self.before(s,b,a.remaining,a.halted,h,tape);
            &&& run.first==(if cut.funded && a.live==Some(self.owner){Some(cut.prefix.len())}else{None})
            &&& cut.prefix.is_prefix_of(run.history) && cut.prefix.is_prefix_of(shadow.history)
            &&& run.first.is_none() ==> run==shadow
        }),decreases tape.len(),
    {
        let z=initial(None,a.remaining,a.halted);
        if tape.len()>0 && (self.environment)(h).is_some(){
            let u=(self.environment)(h).unwrap();let c=(self.host)(game::host_history(h),u.1);
            if meter::fits(b,c.price){
                let x=meter::action(self.owner,c.choice);let paid=meter::debit(b,c.price);
                let (n,row)=game::advance(self.world(false),self.host,s,h,u,tape[0]);
                match c.choice{Choice::Wait=>{},Choice::Stop=>{},Choice::Forward=>{}}
                if !a.halted && a.remaining>0 && c.choice is Forward {
                    self.extends(s,b,a,h,tape);self.extends(s,b,z,h,tape);
                    if a.live!=Some(self.owner){self.unavailable(s,b,a,z,h,tape);}
                }else{
                    self.first_contact(n,paid,route::next(a,x),h.push(row),tape.skip(1));
                    self.unavailable(n,paid,route::next(z,x),initial(None,a.remaining,a.halted || c.choice is Stop),h.push(row),tape.skip(1));
                }
            }
        }
    }
}
}
