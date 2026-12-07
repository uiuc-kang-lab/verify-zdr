//! Confirm an already pending receipt without consuming the observer's EOF probe.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{addressed::{self,Address},application as a,delivery,eager,forward::{self,PublicPort},ideal::{self as i},
    joint as g,joint_view as j,network_ideal::{self as net,receipt,Directive,Sim,Net,Coin,State,Generator},
    order,queue_game as e,routing as r,schedule as s,service};

verus! {
pub open spec fn available(m:i::Memory,a:Address)->bool {
    eager::ready(m,a.socket as nat) && m.pending.contains_key(addressed::key(a))
}
pub open spec fn plan<D:Hash>(idx:Seq<Address>,m:i::Memory,cmd:i::Command)->i::Plan {
    match cmd {
        i::Command::Confirm(a,input) if available(m,a)=>{
            let ready=i::Memory{cursors:m.cursors.update(a.socket as int,r::Cursor{phase:5,offset:0}),..m};
            let p=i::plan::<D>(idx,ready,i::Command::Confirm(a,input));
            i::Plan{next:i::Memory{cursors:m.cursors,..p.next},..p}
        },
        _=>eager::plan::<D>(idx,m,cmd),
    }
}
// ORIGINAL_IDEAL_WORLD

pub open spec fn early<D:Hash>(l:a::State,b:g::Bytes,act:s::Action)->s::State {
    match act {
        s::Action::Confirm(addr,_) if order::exact(l.2,addr.socket as nat) && l.2.pending.contains_key(addressed::key(addr))=>{
            let t=s::advance::<D>(l.0,l.1,order::finish_cursor(l.2,addr.socket as nat),b,act);
            s::State{c:l.2.c,..t}
        },
        _=>order::early::<D>(l,b,act),
    }
}
pub open spec fn source_world<D:Hash>()->g::World<a::State,(),s::Public,g::Bytes,s::Action> {
    |l:a::State,b:g::Bytes,act:s::Action,_:()|{let t=early::<D>(l,b,act);((l.0,l.1,t),t.h.last().public,t.h.last().private)}
}
pub proof fn transition<P:PublicPort,D:Hash>(l:a::State,x:net::State<P>,gen:net::Generator<P>,
    act:s::Action,b:g::Bytes,c:net::Coin)
    requires net::related::<P>(l,x),!(act is NextLaunch) || l.2.c.len()<l.0.len(),
    ensures ({
        let(next,p,delivered)=source_world::<D>()(l,b,act,());
        let(peer,q,other)=world::<P,D>(l.1,gen)(x,b,act,c);
        &&& delivered==other && (p!=q ==> act is Read)
        &&& p==q ==> net::related::<P>(next,peer)
        &&& next.1==l.1 && next.0==l.0 && next.2.h==l.2.h.push(g::Round{signal:b,public:p,private:delivered})
        &&& next.2.c.len()==l.2.c.len()+(if act is NextLaunch {1nat}else{0nat})
        &&& (p is Launched)==(act is NextLaunch)
        &&& !(act is Read) && !(act is NextLaunch) ==> peer.0.1==x.0.1
    }),
{
    if let s::Action::Confirm(a,_)=act {
        if available(x.1.0,a) {
            let st=order::finish_cursor(l.2,a.socket as nat);
            let adjusted=(x.0,(i::project(st),x.1.1));
            net::transition::<P,D>((l.0,l.1,st),adjusted,gen,act,b,c);
        } else {eager::transition::<P,D>(l,x,gen,act,b,c);}
    } else {
        eager::transition::<P,D>(l,x,gen,act,b,c);
        match act {s::Action::Receive(..)=>{},s::Action::Poll(_)=>{},_=>{}}
    }
}
// ORIGINAL_HISTORY_COMPARISON
}
