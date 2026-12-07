//! Handle an addressed receipt immediately after the last public response byte.
use vstd::prelude::*;
use crate::{addressed,ideal as i,queue_game as e,forward};
use crate::network_ideal::{receipt,Directive,Sim,Net,Coin,State,Generator};
use confined_boundary::effects::Hash;
use crate::{addressed::Address, application as a, forward::PublicPort, ideal, joint as g,
    network_ideal as net, order, reader, routing as r, schedule as s};

verus! {

pub open spec fn ready(m:ideal::Memory, i:nat)->bool {
    i<m.cursors.len() && m.cursors[i as int].phase==4 && m.cursors[i as int].offset==61474
        && reader::known(m,order::probe(i))==Some(r::Answer::Bytes(seq![],true))
}

// Evaluate the eager gate with a borrowed table of already observed bytes.
pub fn receipt_ready(sockets:&[crate::driver::Socket],address:usize)->(ok:bool)
    ensures ok==ready(crate::driver::memory(sockets),address as nat),
{
    if address>=sockets.len() || sockets[address].phase!=4 || sockets[address].offset!=61474 {
        return false;
    }
    matches!(crate::driver::answer(sockets,address,1),crate::driver::Local::End)
}

pub proof fn public_gate(m:ideal::Memory,sockets:&[crate::driver::Socket],address:usize)
    requires m.cursors==crate::driver::memory(sockets).cursors, m.seen==crate::driver::memory(sockets).seen,
    ensures ready(m,address as nat)==ready(crate::driver::memory(sockets),address as nat),
{}

// The temporary cursor authorizes precisely this Receive. Keep the actual
// public read cursor so a later read still observes its original end marker.
pub open spec fn plan<D:Hash>(idx:Seq<Address>,m:ideal::Memory,cmd:ideal::Command)->ideal::Plan {
    match cmd {
        ideal::Command::Receive(addr,_,_) if ready(m,addr.socket as nat)=>{
            let input=ideal::Memory{cursors:m.cursors.update(addr.socket as int,r::Cursor{phase:5,offset:0}),..m};
            let p=ideal::plan::<D>(idx,input,cmd);
            ideal::Plan{next:ideal::Memory{cursors:m.cursors,..p.next},..p}
        },
        _=>ideal::plan::<D>(idx,m,cmd),
    }
}

// world() and propose() below are staged from the original restricted
// network experiment, replacing only the receipt planner in propose().
// ORIGINAL_IDEAL_WORLD

pub proof fn transition<P:PublicPort,D:Hash>(l:a::State,x:net::State<P>,gen:net::Generator<P>,
    act:s::Action,b:g::Bytes,c:net::Coin)
    requires net::related::<P>(l,x),!(act is NextLaunch) || l.2.c.len()<l.0.len(),
    ensures ({
        let (next,p,delivered)=order::world::<D>()(l,b,act,());
        let (peer,q,other)=world::<P,D>(l.1,gen)(x,b,act,c);
        &&& delivered==other
        &&& p!=q ==> act is Read
        &&& p==q ==> net::related::<P>(next,peer)
        &&& next.1==l.1 && next.0==l.0
        &&& next.2.h==l.2.h.push(g::Round{signal:b,public:p,private:delivered})
        &&& next.2.c.len()==l.2.c.len()+(if act is NextLaunch {1nat}else{0nat})
        &&& (p is Launched)==(act is NextLaunch)
        &&& !(act is Read) && !(act is NextLaunch) ==> peer.0.1==x.0.1
    }),
{
    if let s::Action::Receive(addr,_,_)=act {
        if order::exact(l.2,addr.socket as nat) {
            let st=order::finish_cursor(l.2,addr.socket as nat);
            let m=ideal::project(st);
            let adjusted=(x.0,(m,x.1.1));
            net::transition::<P,D>((l.0,l.1,st),adjusted,gen,act,b,c);
        } else {net::transition::<P,D>(l,x,gen,act,b,c);}
    } else {
        net::transition::<P,D>(l,x,gen,act,b,c);
        match act {s::Action::Poll(_)=>{},s::Action::Confirm(..)=>{},_=>{}}
    }
}

// A mismatch is charged at the first unequal public read output. A later
// adaptive host may choose different actions after that point.
pub open spec fn missed<P:PublicPort,D:Hash>(l:a::State,x:net::State<P>,gen:net::Generator<P>,
    z:s::Schedule,t:Seq<()>,u:Seq<net::Coin>)->bool decreases t.len() {
    if t.len()==0 || u.len()==0 {false} else {match a::env(z,l.0.len())(l.2.h) {
        None=>false,Some((b,signal))=>{
            let act=(z.host)(g::host_history(l.2.h),signal);
            let (n,p,_)=order::world::<D>()(l,b,act,());
            let (m,q,_)=world::<P,D>(l.1,gen)(x,b,act,u[0]);
            (act is Read && p!=q) || missed::<P,D>(n,m,gen,z,t.skip(1),u.skip(1))
        }
    }}
}

pub proof fn histories<P:PublicPort,D:Hash>(l:a::State,x:net::State<P>,gen:net::Generator<P>,
    z:s::Schedule,t:Seq<()>,u:Seq<net::Coin>)
    requires net::related::<P>(l,x),t.len()==u.len(),a::launches(l.2.h)==l.2.c.len(),
    ensures ({
        let source=order::world::<D>();let sim=world::<P,D>(l.1,gen);
        let env=a::env(z,l.0.len());let h=l.2.h;
        let miss=missed::<P,D>(l,x,gen,z,t,u);
        &&& g::first(source,sim,env,z.host,l,x,h,t,u)==if miss {Some(g::Difference::Public)} else {None}
        &&& (g::run(source,env,z.host,l,h,t)==g::run(sim,env,z.host,x,h,u))==!miss
    }),
    decreases t.len(),
{
    let source=order::world::<D>();let sim=world::<P,D>(l.1,gen);let env=a::env(z,l.0.len());let h=l.2.h;
    g::exact_first(source,sim,env,z.host,l,x,h,t,u);
    if t.len()>0 {if let Some((b,signal))=env(h) {
        let act=(z.host)(g::host_history(h),signal);
        transition::<P,D>(l,x,gen,act,b,u[0]);
        let (n,p,_)=source(l,b,act,()); let (m,q,_)=sim(x,b,act,u[0]);
        if p==q {assert(b==signal);assert(n.2.h.drop_last() =~= h);
            histories::<P,D>(n,m,gen,z,t.skip(1),u.skip(1));}
    }}
}

}
