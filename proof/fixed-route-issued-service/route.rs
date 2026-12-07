use crate::{bridge::{self,Closed},composition::Handler,effects::Io,issuer::Issuer,
            noise_nk::Primitives,nitro_client::{Authority,Initiator},responder_book::{Setup,Port,Endpoint,Factory,Cap},
            route_contract::{self as contract,Device},transparent_driver::{self as service,Policy,End,Witness}};
use vstd::prelude::*;

verus! {
// The only protected constructor takes an externally supplied provider, I/O and
// handler. This route never consults a factory and has exactly one public name.
pub struct NoFactory;
impl<T:Endpoint> Factory<T> for NoFactory {
    fn serve(&mut self,_:usize)->Option<T>{None}
}
pub struct Route<T:Endpoint>{port:Port<T,NoFactory>, credit:usize, halted:bool}
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Action{Wait,Stop,Forward(usize)}
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Outcome{Waiting,Halted,NoCredit,Unavailable,Service(End)}

impl<T:Endpoint> Route<T>{
    pub closed spec fn original(&self)->Option<T>{if self.port.state().size()==0{None}else{self.port.state().held(0)}}
    pub closed spec fn credits(&self)->usize{self.credit}
    pub closed spec fn stopped(&self)->bool{self.halted}
    pub closed spec fn entries(&self)->nat{self.port.state().log().len()}
    pub closed spec fn valid(&self)->bool{
        let b=self.port.state();
        &&& b.valid() && b.grants().is_none() && b.calls()==0 && b.size()<=1
        &&& (b.size()==1 ==> (b.dir(0).2==self.original().is_some())
            && (self.original() matches Some(t) ==> t.qualified() && t.owner()==b.dir(0).0))
    }
    pub fn unavailable(credit:usize)->(r:Self)
        ensures r.valid(),r.original().is_none(),r.entries()==0,r.credits()==credit,!r.stopped(),
    {Self{port:Setup::new(None).router(),credit,halted:false}}
}

pub fn provision<P:Primitives,J:Issuer,A:Authority,N:Initiator,I:Io,H:Handler>(
    device:Device<P,J,A,N>,io:I,handler:H,credit:usize)->(r:Route<Cap<P,J,A,N,I,H>>)
    requires device.pending.is_none(),device.returned@.is_none(),handler.ready(),
    ensures r.valid(),r.entries()==0,r.credits()==credit,!r.stopped(),
        r.original() matches Some(t) && t.owner()==device.configuration.context && t.state().provider()==device
            && t.input()==io.received() && t.output()==io.observed() && t.handler()==handler,
{
    let cap=bridge::enroll(device,io,handler);
    let mut b=Setup::new(None);
    let _=b.admit(cap);
    Route{port:b.router(),credit,halted:false}
}

impl<P:Primitives,J:Issuer,A:Authority,N:Initiator,I:Io,H:Handler> Route<Cap<P,J,A,N,I,H>>{
    pub fn step<W:Policy>(&mut self,action:Action,policy:&mut W)->(out:Outcome)
        requires old(self).valid(),
        ensures ({
            let a=*old(self); let b=*final(self);let before=a.original();
            let charge=!a.stopped() && action is Forward && a.credits()>0;
            &&& b.valid() && b.stopped()==(a.stopped() || action is Stop)
            &&& b.credits() as int==a.credits() as int-if charge{1int}else{0int}
            &&& out is Halted == (a.stopped() || action is Stop)
            &&& out is Waiting == (!a.stopped() && action is Wait)
            &&& out is NoCredit == (!a.stopped() && action is Forward && a.credits()==0)
            &&& out is Service == (charge && before.is_some() && action==Action::Forward(before.unwrap().owner()))
            &&& out is Unavailable == (charge && !(before.is_some() && action==Action::Forward(before.unwrap().owner())))
            &&& match out {Outcome::Service(end)=>{
                let t=before.unwrap();
                &&& before.is_some() && b.original().is_none() && b.entries()==a.entries()+1
                &&& final(policy).calls()==old(policy).calls()+service::plan(end,t.owner())
                &&& exists|closed:Closed<I,H>,v:Option<Witness<P,H,N>>| #[trigger] contract::terminal(t,end,closed,v)
            },_=>b.original()==before && b.entries()==a.entries() && final(policy).calls()==old(policy).calls()}
        }),
    {
        if self.halted{return Outcome::Halted;}
        let owner=match action {
            Action::Wait=>return Outcome::Waiting,
            Action::Stop=>{self.halted=true;return Outcome::Halted;},
            Action::Forward(id)=>id,
        };
        if self.credit==0{return Outcome::NoCredit;}
        self.credit-=1;
        match self.port.relay(0,owner,policy) {
            Some(end)=>Outcome::Service(end),
            None=>Outcome::Unavailable,
        }
    }
}
}
