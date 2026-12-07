//! Only the reachable, single consumption of the protected publisher needs comparison.
use vstd::prelude::*;
use crate::{resource_joint as game,fixed_round as gate,route_shadow::Experiment,route_deadline::{self as meter,Budget}};
verus! {
impl<F,M,K,T,P,U,D,L> Experiment<F,M,K,T,P,U,D,L>{
    pub open spec fn same_public_driver(self,other:Self)->bool {
        self.owner==other.owner && self.host==other.host && self.environment==other.environment
        && self.fallback==other.fallback && self.propose==other.propose && self.functionality==other.functionality
    }
    pub open spec fn at_first(self,other:Self,s:(F,M),b:Budget,a:gate::Account,h:game::History<P>,tape:Seq<(K,T)>)->bool
        decreases tape.len(),
    {
        if tape.len()==0 || (self.environment)(h).is_none(){true}else{
            let u=(self.environment)(h).unwrap();let c=(self.host)(game::host_history(h),u.1);
            let target=meter::action(self.owner,c.choice);
            if !meter::fits(b,c.price){true}else if gate::kind(a,target) is Enter {
                game::advance(self.world(true),self.host,s,h,u,tape[0])==game::advance(other.world(true),other.host,s,h,u,tape[0])
            }else{
                let (n,row)=game::advance(self.world(false),self.host,s,h,u,tape[0]);
                self.at_first(other,n,meter::debit(b,c.price),gate::next(a,target),h.push(row),tape.skip(1))
            }
        }
    }
    pub proof fn spent(self,y:Self,s:(F,M),b:Budget,a:gate::Account,h:game::History<P>,tape:Seq<(K,T)>)
        requires self.same_public_driver(y),a.live.is_none(),
        ensures self.execute(s,b,a,h,tape)==y.execute(s,b,a,h,tape),
        decreases tape.len(),
    {
        if tape.len()>0 && (self.environment)(h).is_some(){let u=(self.environment)(h).unwrap();
            let c=(self.host)(game::host_history(h),u.1);
            if meter::fits(b,c.price){let target=meter::action(self.owner,c.choice);
                let (n,row)=game::advance(self.world(false),self.host,s,h,u,tape[0]);
                self.spent(y,n,meter::debit(b,c.price),gate::next(a,target),h.push(row),tape.skip(1));
            }
        }
    }
    pub proof fn same_run(self,y:Self,s:(F,M),b:Budget,a:gate::Account,h:game::History<P>,tape:Seq<(K,T)>)
        requires self.same_public_driver(y),self.at_first(y,s,b,a,h,tape),
        ensures self.execute(s,b,a,h,tape)==y.execute(s,b,a,h,tape),
        decreases tape.len(),
    {
        if tape.len()>0 && (self.environment)(h).is_some(){let u=(self.environment)(h).unwrap();
            let c=(self.host)(game::host_history(h),u.1);
            if meter::fits(b,c.price){let target=meter::action(self.owner,c.choice);let e=gate::kind(a,target) is Enter;
                let (n,row)=game::advance(self.world(e),self.host,s,h,u,tape[0]);
                let paid=meter::debit(b,c.price);let next=gate::next(a,target);
                if e{self.spent(y,n,paid,next,h.push(row),tape.skip(1));}
                else{self.same_run(y,n,paid,next,h.push(row),tape.skip(1));}
            }
        }
    }
}
}
