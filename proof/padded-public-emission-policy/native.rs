//! Once-enrolled single-socket specialization of the public policy.
use vstd::prelude::*;
use confined_boundary::{composition::Transport,effects::{self,Io},handshake::Endpoint,noise_nk::Primitives};
use crate::{emission as e,ideal_sender as s,poll};
verus! {
pub struct Gate{socket:usize,who:u64,serial:u64,seen:bool,requested:bool,responded:bool}
impl Gate{
    pub closed spec fn at(&self)->usize{self.socket}
    pub closed spec fn watch(&self)->(u64,u64){(self.who,self.serial)}
    pub closed spec fn seen(&self)->bool{self.seen}
    pub closed spec fn issued(&self)->(bool,bool){(self.requested,self.responded)}
    pub fn new(socket:usize,who:u64,serial:u64)->(g:Self)
        ensures g.at()==socket,g.watch()==(who,serial),!g.seen(),g.issued()==(false,false),
    {Self{socket,who,serial,seen:false,requested:false,responded:false}}
    // Called after a source monitor has delivered this notice to the public observer.
    pub fn delivered(&mut self,n:&poll::Notice)
        ensures final(self).at()==old(self).at(),final(self).watch()==old(self).watch(),final(self).issued()==old(self).issued(),
            final(self).seen()==(old(self).seen() || n.fields()==(old(self).watch().0,old(self).watch().1,poll::Code::Cancel)),
    {
        let (who,serial,code)=n.disclosed();
        if who==self.who && serial==self.serial && matches!(code,poll::Code::Cancel){self.seen=true;}
    }
    pub open spec fn pick(&self)->Option<s::Call>{
        if !self.issued().0{Some(e::request(self.at() as nat))}
        else if self.seen() && !self.issued().1{Some(e::response(self.at() as nat))}else{None}
    }
    // The return is actuator I/O status. It is not a protected handler return.
    pub fn attempt<P:Primitives,I:Io>(&mut self,client:&mut s::Enrolled<P>,server:&mut s::Enrolled<P>,io:&mut I)->(out:Option<bool>)
        requires old(client).address()==old(self).at(),old(server).address()==old(self).at(),
            old(client).direction()==s::Flow::Request,old(client).transport().endpoint()==Endpoint::Client,
            old(server).direction()==s::Flow::Response,old(server).transport().endpoint()==Endpoint::Server,
        ensures final(self).watch()==old(self).watch(),final(self).seen()==old(self).seen(),final(self).at()==old(self).at(),
            out.is_some()==old(self).pick().is_some(),
            old(self).pick().is_none() ==> *final(client)==*old(client) && *final(server)==*old(server) && *final(io)==*old(io) && *final(self)==*old(self),
            old(self).pick() matches Some(c) ==> {
                let request=c.flow is Request;
                let before=if request{old(client).transport()}else{old(server).transport()};
                let wire=effects::frame(P::seal_model(before.send_key(),0,seq![],s::operand(c.flow)));
                &&& c.socket==old(self).at() && final(self).issued()==(true,old(self).issued().1 || !request)
                &&& if request{*final(server)==*old(server) && final(client).transport().send_used()}
                    else{*final(client)==*old(client) && final(server).transport().send_used()}
                &&& effects::extension(old(io).observed(),final(io).observed(),wire)
                &&& out==Some(true) ==> final(io).observed()==old(io).observed()+wire
            },
    {
        if !self.requested{
            self.requested=true;Some(client.publish(self.socket,s::Flow::Request,io))
        }else if self.seen && !self.responded{
            self.responded=true;Some(server.publish(self.socket,s::Flow::Response,io))
        }else{None}
    }
}
pub proof fn policy(g:Gate,h:e::History,signal:crate::joint::Bytes,act:e::Action,own:Seq<e::Move>)
    requires !(act is Halt),!(act matches crate::timed::Action::Ordinary(crate::schedule::Action::NextLaunch)),
        g.at()<own.filter(|x:e::Move|x is Launch).len(),
        !own.contains(e::Move::Send(e::request(g.at() as nat),false)),!own.contains(e::Move::Send(e::response(g.at() as nat),false)),
        g.issued().0==own.contains(e::Move::Send(e::request(g.at() as nat),true)),
        g.issued().1==own.contains(e::Move::Send(e::response(g.at() as nat),true)),
        g.seen()==h.contains(e::observation(g.watch().0,g.watch().1,poll::Code::Cancel)),
    ensures g.pick()==e::arm(e::decide(e::after_notice(g.watch().0,g.watch().1,poll::Code::Cancel,g.at() as nat),h,signal,act,own)),
{}
}
