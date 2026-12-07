//! Evaluate the actual stopped rich score on both arms and integrate independent participant coins.
use vstd::prelude::*;
use confined_boundary::{effects::Hash,noise_nk::Primitives};
use crate::{designation as d,dynamic as x,hybrid as h,machine as m,normalized,prices,queue_game as queue};
use roster::{noise,support,traffic,two,workers as w};
verus! {
pub open spec fn filled<P:Primitives,B,C>(p:x::Platform<P,B,C>,coins:Seq<x::Bytes>)->x::Platform<P,B,C>{x::Platform{coins,..p}}
pub proof fn size<N:noise::Primitives>(s:h::Roster,u:w::Rows,bit:bool)
    ensures h::channels::<N>(s,u,bit).len()==s.len(),decreases s.len(),
{if s.len()>0{size::<N>(s.drop_last(),u.drop_last(),bit);}}
pub open spec fn end<N:noise::Primitives,D:Hash,P:Primitives,B,C>(s:h::Roster,p:x::Platform<P,B,C>,q:queue::State<()>,b:B,tape:Seq<C>,n:nat,bit:bool,u:w::Rows)->x::State<B,C>{
    x::run::<D,_,_,_>(h::channels::<N>(s,u,bit),p,x::initial(p,q,b,tape),n)
}
pub open spec fn count<N:noise::Primitives,D:Hash,P:Primitives,B,C>(s:h::Roster,p:x::Platform<P,B,C>,q:queue::State<()>,b:B,tape:Seq<C>,n:nat,bit:bool)->nat{
    w::integrate(h::laws(s),|u:w::Rows|{
        let v=end::<N,D,_,_,_>(s,p,q,b,tape,n,bit,u);let obs=x::setup(p,v).observer;
        w::value((obs.vote)(v.app.history,v.app.actor.1.saved,v.app.actor.1.inbox).0)
    })
}
pub proof fn identity<N:noise::Primitives,D:Hash,P:Primitives,B,C>(s:h::Roster,p:x::Platform<P,B,C>,q:queue::State<()>,b:B,tape:Seq<C>,n:nat,bit:bool)
    requires s.len()==p.base.idx.len(),s.len()==p.coins.len(),
    ensures count::<N,D,_,_,_>(s,p,q,b,tape,n,bit)==h::score::<N,_>(s,seq![],x::driver::<D,_,_,_>(p),x::initial(p,q,b,tape),n,bit),
        forall|u:w::Rows|x::current(p.base.config,#[trigger] end::<N,D,P,B,C>(s,p,q,b,tape,n,bit,u)),
{
    let drv=x::driver::<D,_,_,_>(p);let init=x::initial(p,q,b,tape);
    let a=|u:w::Rows|{let v=end::<N,D,_,_,_>(s,p,q,b,tape,n,bit,u);let obs=x::setup(p,v).observer;
        w::value((obs.vote)(v.app.history,v.app.actor.1.saved,v.app.actor.1.inbox).0)};
    let g=|u:w::Rows|h::vote(h::channels::<N>(s,u,bit)+seq![],drv,init,n);
    assert forall|u:w::Rows|{let v=#[trigger] end::<N,D,P,B,C>(s,p,q,b,tape,n,bit,u);
        x::current(p.base.config,v) && a(u)==g(u)} by{
        let cs=h::channels::<N>(s,u,bit);let st=m::initial(init,cs.len());size::<N>(s,u,bit);assert(cs+seq![] =~= cs);
        x::same_run::<D,_,_,_>(cs,p,st,n);x::replayed::<D,_,_,_>(cs,p,st,n);
    }
    assert(a =~= g);
}
pub open spec fn priced<N:noise::Primitives,D:Hash,P:Primitives,B,C>(s:h::Roster,p:x::Platform<P,B,C>,q:queue::State<()>,b:B,tape:Seq<C>,n:nat,d:nat,caps:Seq<nat>)->bool{
    let drv=x::driver::<D,_,_,_>(p);let init=x::initial(p,q,b,tape);
    s.len()==p.coins.len() && s.len()==p.base.idx.len() && h::valid::<N,_>(s,seq![],drv,init,n) && normalized::priced::<N,_>(s,seq![],drv,init,n,d,caps)
}
pub proof fn fixed<N:noise::Primitives,D:Hash,P:Primitives,B,C>(s:h::Roster,p:x::Platform<P,B,C>,q:queue::State<()>,b:B,tape:Seq<C>,n:nat,d:nat,caps:Seq<nat>)
    requires d>0,two::scale()>0,priced::<N,D,_,_,_>(s,p,q,b,tape,n,d,caps),
    ensures d*traffic::dist(count::<N,D,_,_,_>(s,p,q,b,tape,n,true),count::<N,D,_,_,_>(s,p,q,b,tape,n,false))<=support::mass(h::laws(s))*prices::total(caps),
{
    identity::<N,D,_,_,_>(s,p,q,b,tape,n,true);identity::<N,D,_,_,_>(s,p,q,b,tape,n,false);
    normalized::comparison::<N,_>(s,x::driver::<D,_,_,_>(p),x::initial(p,q,b,tape),n,d,caps);
}
pub proof fn application<N:noise::Primitives,D:Hash,P:Primitives,B,C>(s:h::Roster,p:x::Platform<P,B,C>,q:queue::State<()>,b:B,tape:Seq<C>,n:nat,d:nat,caps:Seq<nat>,laws:Seq<d::Law<x::Bytes>>)
    requires s.len()==laws.len(),d>0,two::scale()>0,d::supported(laws,seq![],|coins:Seq<x::Bytes>|priced::<N,D,P,B,C>(s,filled(p,coins),q,b,tape,n,d,caps)),
    ensures ({let left=|coins:Seq<x::Bytes>|count::<N,D,P,B,C>(s,filled(p,coins),q,b,tape,n,true);
        let right=|coins:Seq<x::Bytes>|count::<N,D,P,B,C>(s,filled(p,coins),q,b,tape,n,false);
        d*traffic::dist(d::integrate(laws,seq![],left),d::integrate(laws,seq![],right))<=d::mass(laws)*(support::mass(h::laws(s))*prices::total(caps))}),
{
    let left=|coins:Seq<x::Bytes>|count::<N,D,P,B,C>(s,filled(p,coins),q,b,tape,n,true);
    let right=|coins:Seq<x::Bytes>|count::<N,D,P,B,C>(s,filled(p,coins),q,b,tape,n,false);
    let ok=|coins:Seq<x::Bytes>|priced::<N,D,P,B,C>(s,filled(p,coins),q,b,tape,n,d,caps);
    let cap=support::mass(h::laws(s))*prices::total(caps);let goal=|c:Seq<x::Bytes>|d*traffic::dist(left(c),right(c))<=cap;
    assert forall|c:Seq<x::Bytes>|#[trigger] ok(c) implies goal(c) by{fixed::<N,D,_,_,_>(s,filled(p,c),q,b,tape,n,d,caps);}
    d::widen(laws,seq![],ok,goal);d::product(laws,seq![],left,right,d,cap);
}
}
