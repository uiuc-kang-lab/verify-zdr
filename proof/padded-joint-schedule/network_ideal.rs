//! Locate the first mismatch while the public network generator uses the restricted port.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{addressed::{self,Address},application as app,forward::{self,PublicPort},ideal as i,
    joint as g,queue_game as e,routing as r,schedule as s};
verus! {
pub enum Net {Launch,Read(r::Read)}
pub open spec fn receipt(a:s::Action)->Option<i::Command> {
    match a {s::Action::Receive(x,p,t)=>Some(i::Command::Receive(x,p,t)),
        s::Action::Poll(x)=>Some(i::Command::Poll(x)),s::Action::Confirm(x,t)=>Some(i::Command::Confirm(x,t)),_=>None}
}
pub type Sim=(i::Memory,Seq<u8>);
pub type State<P>=((e::State<()>,<P as PublicPort>::State),Sim);
pub type Coin=((),Seq<u8>);
pub struct Generator<P:PublicPort> {
    pub ask:spec_fn(Sim,Net,Seq<u8>)->Option<P::Command>,
    pub finish:spec_fn(Sim,Net,Seq<u8>,Option<P::Reply>)->(Seq<u8>,r::Answer),
}
pub enum Directive<P:PublicPort> {Receipt(i::Plan),Network(Net,Option<P::Command>)}
pub open spec fn propose<P:PublicPort,D:Hash>(idx:Seq<Address>,gen:Generator<P>,m:Sim,a:s::Action,c:Seq<u8>)->Directive<P> {
    match receipt(a) {Some(cmd)=>Directive::Receipt(i::plan::<D>(idx,m.0,cmd)),None=>{
        let n=match a {s::Action::Read(q)=>Net::Read(q),_=>Net::Launch};
        Directive::Network(n,(gen.ask)(m,n,c))
    }}
}
pub open spec fn world<P:PublicPort,D:Hash>(idx:Seq<Address>,gen:Generator<P>)
    ->g::World<State<P>,Coin,s::Public,g::Bytes,s::Action> {
    g::ideal(|m:Sim,a:s::Action,c:Seq<u8>|propose::<P,D>(idx,gen,m,a,c),
        |f:(e::State<()>,P::State),_:g::Bytes,_:s::Action,d:Directive<P>,_:()|match d {
            Directive::Receipt(p)=>match p.poll {
                Some((a,done))=>{let (q,_,private)=addressed::poll(f.0,a,done);((q,f.1),None,private)},
                None=>(f,None,seq![]),
            },
            Directive::Network(_,Some(cmd))=>{
                let(next,reply,_)=forward::activation::<P>(f.1,cmd);
                ((f.0,next),Some(reply),seq![])
            },Directive::Network(_,None)=>(f,None,seq![]),
        },
        |m:Sim,_:s::Action,d:Directive<P>,out:Option<P::Reply>,c:Seq<u8>|match d {
            Directive::Receipt(p)=>((p.next,m.1),p.visible),
            Directive::Network(n,_)=>{
                let (local,answer)=(gen.finish)(m,n,c,out);
                let event=match n {Net::Launch=>s::Public::Launched(m.0.cursors.len()),Net::Read(q)=>s::Public::Read(q,answer)};
                ((i::ingest(m.0,event),local),event)
            },
        })
}
pub open spec fn related<P:PublicPort>(l:app::State,x:State<P>)->bool {
    x.0.0==l.2.queue.0 && x.1.0==i::project(l.2)
}
pub open spec fn initial<P:PublicPort>(q:e::State<()>,port:P::State)->State<P> {
    ((q,port),(i::empty(),seq![]))
}
pub proof fn common_start<P:PublicPort>(v:crate::workers::Views,idx:Seq<Address>,q:e::State<()>,port:P::State)
    ensures related::<P>((v,idx,s::initial(q)),initial::<P>(q,port)),
{ i::initialized(q); }
pub proof fn transition<P:PublicPort,D:Hash>(l:app::State,x:State<P>,gen:Generator<P>,a:s::Action,b:g::Bytes,c:Coin)
    requires related::<P>(l,x),!(a is NextLaunch) || l.2.c.len()<l.0.len(),
    ensures ({
        let (n,p,privs)=app::world::<D>()(l,b,a,());
        let (m,q,privt)=world::<P,D>(l.1,gen)(x,b,a,c);
        &&& privs==privt
        &&& p!=q ==> a is Read
        &&& p==q ==> related::<P>(n,m)
        &&& n.2.h==l.2.h.push(g::Round{signal:b,public:p,private:privs})
        &&& n.2.c.len()==l.2.c.len()+(if a is NextLaunch {1nat}else{0nat})
        &&& (p is Launched)==(a is NextLaunch)
    }),
{
    if let Some(cmd)=receipt(a){
        assert(a==i::adapt(cmd)) by {match a {s::Action::Receive(..)=>{},s::Action::Confirm(..)=>{},_=>{}}}
        i::receipt::<D>(l.0,l.1,l.2,b,cmd);
        match cmd {i::Command::Receive(..)=>{},i::Command::Poll(_)=>{},i::Command::Confirm(..)=>{}}
    }else{i::public_step::<D>(l.0,l.1,l.2,b,a);}
}
pub type Pair<P>=g::Pair<app::State,State<P>,(),Coin,s::Public,g::Bytes,s::Action>;
// Return the first reached differing addressed read and its position in the joint history.
pub struct Witness {pub position:nat,pub query:r::Read,pub source:r::Answer,pub simulated:r::Answer}
pub open spec fn mismatch<P:PublicPort,D:Hash>(l:app::State,x:State<P>,gen:Generator<P>,z:s::Schedule,t:Seq<()>,u:Seq<Coin>)
    ->Option<Witness> decreases t.len(),
{
    if t.len()==0 || u.len()==0 {None} else {match app::env(z,l.0.len())(l.2.h) {
        None=>None,Some(cmd)=>{
            let(n,a)=g::advance(app::world::<D>(),z.host,l,l.2.h,cmd,t[0]);
            let(m,b)=g::advance(world::<P,D>(l.1,gen),z.host,x,l.2.h,cmd,u[0]);
            match (a.public,b.public) {
                (s::Public::Read(q,p),s::Public::Read(_,r)) if p!=r=>
                    Some(Witness{position:l.2.h.len(),query:q,source:p,simulated:r}),
                _=>mismatch::<P,D>(n,m,gen,z,t.skip(1),u.skip(1)),
            }
        }
    }}
}
pub proof fn first<P:PublicPort,D:Hash>(l:app::State,x:State<P>,gen:Generator<P>,z:s::Schedule,t:Seq<()>,u:Seq<Coin>)
    requires related::<P>(l,x),t.len()==u.len(),app::launches(l.2.h)==l.2.c.len(),
    ensures ({
        let a=app::world::<D>();let b=world::<P,D>(l.1,gen);let env=app::env(z,l.0.len());let h=l.2.h;
        &&& g::first(a,b,env,z.host,l,x,h,t,u)!=Some(g::Difference::Private)
        &&& (g::first(a,b,env,z.host,l,x,h,t,u)==Some(g::Difference::Public)) ==
            mismatch::<P,D>(l,x,gen,z,t,u).is_some()
        &&& match mismatch::<P,D>(l,x,gen,z,t,u) {
            Some(w)=>w.source!=w.simulated && h.len()<=w.position<h.len()+t.len(), None=>true,
        }
        &&& (g::first(a,b,env,z.host,l,x,h,t,u)==Some(g::Difference::Public)) ==
            (g::run(a,env,z.host,l,h,t)!=g::run(b,env,z.host,x,h,u))
    }),decreases t.len(),
{
    let a=app::world::<D>();let b=world::<P,D>(l.1,gen);let env=app::env(z,l.0.len());let h=l.2.h;
    g::exact_first(a,b,env,z.host,l,x,h,t,u);
    if t.len()>0 {if let Some((sig,signal))=env(h) {
        let act=(z.host)(g::host_history(h),signal);
        transition::<P,D>(l,x,gen,act,sig,u[0]);
        let (n,row)=g::advance(a,z.host,l,h,(sig,signal),());
        let (m,other)=g::advance(b,z.host,x,h,(sig,signal),u[0]);
        if row.public!=other.public {
            assert(act is Read);
            match act {s::Action::Read(q)=>{},_=>{}}
        }
        if row.public==other.public {
            assert(sig==signal);assert(n.2.h.drop_last() =~= h);
            first::<P,D>(n,m,gen,z,t.skip(1),u.skip(1));
        }
    }}
}
pub open spec fn row<P:PublicPort>(l:app::State,x:State<P>,z:s::Schedule,u:Seq<((),Coin)>)->Pair<P> {
    g::Pair{env:app::env(z,l.0.len()),host:z.host,test:z.test,left:l,right:x,tape:u}
}
pub proof fn pointwise<P:PublicPort,D:Hash>(l:app::State,x:State<P>,gen:Generator<P>,z:s::Schedule,u:Seq<((),Coin)>)
    requires related::<P>(l,x),l.2.h.len()==0,l.2.c.len()==0,
    ensures ({
        let p=row::<P>(l,x,z,u);let a=app::world::<D>();let b=world::<P,D>(l.1,gen);
        let bad=if g::cause(a,b,p)==Some(g::Difference::Public){1nat}else{0nat};
        &&& g::cause(a,b,p)!=Some(g::Difference::Private)
        &&& g::bit(a,g::ltrial(p))<=g::bit(b,g::rtrial(p))+bad
        &&& g::bit(b,g::rtrial(p))<=g::bit(a,g::ltrial(p))+bad
    }),
{
    assert(l.2.h =~= seq![]);
    let p=row::<P>(l,x,z,u);
    first::<P,D>(l,x,gen,z,g::ltrial(p).tape,g::rtrial(p).tape);
}

pub open spec fn enrolled<P:PublicPort>(p:Pair<P>,idx:Seq<Address>,z:s::Schedule)->bool {
    p==row::<P>(p.left,p.right,z,p.tape) && p.left.1==idx && related::<P>(p.left,p.right)
        && p.left.2.h.len()==0 && p.left.2.c.len()==0
}
pub proof fn weighted<P:PublicPort,D:Hash>(rows:app::Law<Pair<P>>,idx:Seq<Address>,z:s::Schedule,gen:Generator<P>)
    requires forall|j:int|0<=j<rows.len() ==> enrolled::<P>(#[trigger] rows[j].0,idx,z),
    ensures ({
        let a=app::world::<D>();let b=world::<P,D>(idx,gen);
        let net=g::shared_bit::passes(rows,|p:Pair<P>|g::cause(a,b,p)==Some(g::Difference::Public));
        let x=g::shared_bit::accepts(a,g::pushforward(rows,|p|g::ltrial(p)));
        let y=g::shared_bit::accepts(b,g::pushforward(rows,|p|g::rtrial(p)));
        &&& g::shared_bit::loss(a,b,rows)==net
        &&& x<=y+net && y<=x+net
    }),decreases rows.len(),
{
    let a=app::world::<D>();let b=world::<P,D>(idx,gen);
    if rows.len()>0 {
        let p=rows.last().0;
        assert(enrolled::<P>(rows[rows.len()-1].0,idx,z));
        pointwise::<P,D>(p.left,p.right,gen,z,p.tape);
        assert forall|j:int|0<=j<rows.drop_last().len() implies
            enrolled::<P>(#[trigger] rows.drop_last()[j].0,idx,z) by {assert(rows.drop_last()[j]==rows[j]);}
        weighted::<P,D>(rows.drop_last(),idx,z,gen);
    }
    g::joint_bound(a,b,rows);
}
}
