//! Addressed application and shared-responder actions in one adaptive execution.
include!("../ideal-attestation/joint_game.rs");
pub mod forward;
use forward::{activation, PublicPort};

verus! {

pub enum Action<H,A> { Handshake(H), Application(A) }
pub type H<P> = <P as PublicPort>::Command;
pub type V<P> = <P as PublicPort>::Reply;
pub type R<P> = <P as PublicPort>::State;
pub type Move<P,A> = Action<H<P>,A>;
pub type State<P,S> = (R<P>,S,nat);
pub type App<P,S,C,U,A> = World<(R<P>,S),C,V<P>,U,A>;
pub type Mixed<P,S,C,U,A> = World<State<P,S>,C,V<P>,U,Move<P,A>>;
pub type Observe<P,S> = spec_fn(S,H<P>,V<P>)->S;

// Honest endpoint notifications are private. The public forwarder sees only
// the reply, including whatever timing and partial I/O the port exposes.
pub type Notify<P> = spec_fn(R<P>,H<P>,R<P>,V<P>)->Seq<(Address,bool)>;
pub open spec fn connections<P:PublicPort>(notify:Notify<P>,r:R<P>,h:H<P>,n:R<P>,v:V<P>)
    -> Seq<PrivateReply> {
    notify(r,h,n,v).map(|_:int,x:(Address,bool)| PrivateReply {
        address:x.0, reply:if x.1 {Reply::Connected} else {Reply::Closed},
    })
}

pub open spec fn mixed<P:PublicPort,S,C,U,A>(forwarded:bool, notify:Notify<P>,
    observe:Observe<P,S>, app:App<P,S,C,U,A>) -> Mixed<P,S,C,U,A> {
    |s:State<P,S>, u:U, action:Move<P,A>, coin:C| match action {
        Action::Handshake(h) => {
            let (r,v,k) = if forwarded { activation::<P>(s.0,h) } else {
                let (r,v) = P::transition(s.0,h); (r,v,1nat)
            };
            ((r,observe(s.1,h,v),s.2+k),v,connections::<P>(notify,s.0,h,r,v))
        },
        Action::Application(a) => {
            let ((r,next),v,private) = app((s.0,s.1),u,a,coin);
            ((r,next,s.2),v,private)
        },
    }
}

// Put the protected registry on the functionality side of the existing ideal
// interface. The simulator's propose/publish calls receive only its own
// state, public action, coins, directive and permitted release.
pub open spec fn ideal_app<P:PublicPort,F,M,K,T,U,A,D,L>(
    propose:Propose<M,A,T,D>, functionality:Functionality<(R<P>,F),U,A,D,K,L>,
    publish:Publish<M,A,D,L,T,V<P>>,
) -> App<P,(F,M),(K,T),U,A> {
    |s:(R<P>,(F,M)),u:U,a:A,c:(K,T)| {
        let (((r,f),m),v,private) = ideal(propose,functionality,publish)(((s.0,s.1.0),s.1.1),u,a,c);
        ((r,(f,m)),v,private)
    }
}

// A reached command may depend on shared platform state as well as its
// addressed epoch. Each later operation checks its own guard on its actual
// successor states, including after an application operation or a switch.
pub type Related<P> = spec_fn(R<P>,R<P>,H<P>)->bool;
pub open spec fn same_replies<P:PublicPort>(notify:Notify<P>,l:R<P>,r:R<P>,h:H<P>)->bool {
    let (ln,lv)=P::transition(l,h);
    let (rn,rv)=P::transition(r,h);
    lv==rv && connections::<P>(notify,l,h,ln,lv)==connections::<P>(notify,r,h,rn,rv)
}
pub open spec fn preserves<P:PublicPort>(rel:Related<P>,notify:Notify<P>) -> bool {
    forall|l:R<P>,r:R<P>,h:H<P>| #[trigger] rel(l,r,h) ==> same_replies::<P>(notify,l,r,h)
}
pub open spec fn precise<P:PublicPort>(rel:Related<P>,notify:Notify<P>) -> bool {
    forall|l:R<P>,r:R<P>,h:H<P>| #[trigger] rel(l,r,h) == same_replies::<P>(notify,l,r,h)
}
pub proof fn equality_preserves<P:PublicPort>(notify:Notify<P>)
    ensures preserves::<P>(|l,r,_| l==r,notify),
            precise::<P>(|l,r,h| same_replies::<P>(notify,l,r,h),notify)
{}

// Charge the first differing application observation, or the first *reached*
// handshake for which the paired registries no longer satisfy the relation.
// A hidden difference repaired before another handshake need incur no cost.
pub enum Charge { Public, Private, Responder }
pub open spec fn charge<P:PublicPort,S,T,C,D,U,A>(
    rel:Related<P>, left:Mixed<P,S,C,U,A>, right:Mixed<P,T,D,U,A>,
    env:Env<V<P>,U>, host:Host<V<P>,Move<P,A>>, s:State<P,S>, t:State<P,T>,
    h:History<V<P>>, coins:Seq<(C,D)>,
) -> Option<Charge>
    decreases coins.len(),
{
    if coins.len()==0 {None} else {
        match env(h) {
            None => None,
            Some(cmd) => {
                let action=host(host_history(h),cmd.1);
                let (next,x)=advance(left,host,s,h,cmd,coins[0].0);
                let (other,y)=advance(right,host,t,h,cmd,coins[0].1);
                match action {
                    Action::Handshake(q) if !rel(s.0,t.0,q) => Some(Charge::Responder),
                    Action::Application(_) if x.public != y.public => Some(Charge::Public),
                    Action::Application(_) if x.private != y.private => Some(Charge::Private),
                    _ => charge::<P,S,T,C,D,U,A>(rel,left,right,env,host,next,other,h.push(x),coins.skip(1)),
                }
            },
        }
    }
}

pub proof fn first_charge<P:PublicPort,S,T,C,D,U,A>(
    rel:Related<P>, notify:Notify<P>, lo:Observe<P,S>, ro:Observe<P,T>,
    la:App<P,S,C,U,A>, ra:App<P,T,D,U,A>, lf:bool, rf:bool,
    env:Env<V<P>,U>, host:Host<V<P>,Move<P,A>>, s:State<P,S>, t:State<P,T>,
    h:History<V<P>>, coins:Seq<(C,D)>,
)
    requires preserves::<P>(rel,notify),
    ensures ({
        let l=mixed::<P,S,C,U,A>(lf,notify,lo,la);
        let r=mixed::<P,T,D,U,A>(rf,notify,ro,ra);
        let event=charge::<P,S,T,C,D,U,A>(rel,l,r,env,host,s,t,h,coins);
        let d=first(l,r,env,host,s,t,h,coins.map(|_:int,c:(C,D)| c.0),coins.map(|_:int,c:(C,D)| c.1));
        match event {
            None => d.is_none(),
            Some(Charge::Public) => d == Some(Difference::Public),
            Some(Charge::Private) => d == Some(Difference::Private),
            Some(Charge::Responder) => precise::<P>(rel,notify) ==> d.is_some(),
        }
    }),
    decreases coins.len(),
{
    if coins.len()>0 {
        if let Some(cmd)=env(h) {
            let l=mixed::<P,S,C,U,A>(lf,notify,lo,la);
            let r=mixed::<P,T,D,U,A>(rf,notify,ro,ra);
            let a=host(host_history(h),cmd.1);
            let (ls,x)=advance(l,host,s,h,cmd,coins[0].0);
            let (rs,y)=advance(r,host,t,h,cmd,coins[0].1);
            if let Action::Handshake(q)=a {
                if rel(s.0,t.0,q) {
                    assert(same_replies::<P>(notify,s.0,t.0,q));
                    assert(x==y);
                } else if precise::<P>(rel,notify) {
                    assert(!same_replies::<P>(notify,s.0,t.0,q));
                    assert(x!=y);
                }
            }
            if x==y {
                assert(coins.map(|_:int,c:(C,D)| c.0).skip(1) =~= coins.skip(1).map(|_:int,c:(C,D)| c.0));
                assert(coins.map(|_:int,c:(C,D)| c.1).skip(1) =~= coins.skip(1).map(|_:int,c:(C,D)| c.1));
                first_charge::<P,S,T,C,D,U,A>(rel,notify,lo,ro,la,ra,lf,rf,env,host,ls,rs,h.push(x),coins.skip(1));
            }
        }
    }
}

pub type Paired<P,S,T,C,D,U,A> = Pair<State<P,S>,State<P,T>,C,D,V<P>,U,Move<P,A>>;
pub open spec fn charges<P:PublicPort,S,T,C,D,U,A>(rel:Related<P>,left:Mixed<P,S,C,U,A>,
    right:Mixed<P,T,D,U,A>,rows:Law<Paired<P,S,T,C,D,U,A>>) -> nat {
    expectation(rows, |p:Paired<P,S,T,C,D,U,A>| if charge::<P,S,T,C,D,U,A>(
        rel,left,right,p.env,p.host,p.left,p.right,Seq::empty(),p.tape).is_some() {1nat} else {0})
}

pub proof fn covers_loss<P:PublicPort,S,T,C,D,U,A>(
    rel:Related<P>, notify:Notify<P>, lo:Observe<P,S>, ro:Observe<P,T>,
    la:App<P,S,C,U,A>, ra:App<P,T,D,U,A>, lf:bool, rf:bool, rows:Law<Paired<P,S,T,C,D,U,A>>,
)
    requires preserves::<P>(rel,notify),
    ensures ({
        let l=mixed::<P,S,C,U,A>(lf,notify,lo,la);
        let r=mixed::<P,T,D,U,A>(rf,notify,ro,ra);
        let charged=charges::<P,S,T,C,D,U,A>(rel,l,r,rows);
        &&& shared_bit::loss(l,r,rows) <= charged <= weight(rows)
        &&& precise::<P>(rel,notify) ==> shared_bit::loss(l,r,rows)==charged
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let l=mixed::<P,S,C,U,A>(lf,notify,lo,la);
        let r=mixed::<P,T,D,U,A>(rf,notify,ro,ra);
        let (p,w)=rows.last();
        first_charge::<P,S,T,C,D,U,A>(rel,notify,lo,ro,la,ra,lf,rf,
            p.env,p.host,p.left,p.right,Seq::empty(),p.tape);
        covers_loss::<P,S,T,C,D,U,A>(rel,notify,lo,ro,la,ra,lf,rf,rows.drop_last());
        let event=charge::<P,S,T,C,D,U,A>(rel,l,r,p.env,p.host,p.left,p.right,Seq::empty(),p.tape);
        let d=cause(l,r,p);
        assert(d.is_some() ==> event.is_some());
        if precise::<P>(rel,notify) {
            assert(event.is_some() == d.is_some());
            match d { Some(Difference::Public)=>{}, Some(Difference::Private)=>{}, None=>{} }
            assert((if d==Some(Difference::Public) {w} else {0})+(if d==Some(Difference::Private) {w} else {0})
                == if event.is_some() {w} else {0});
            assert(shared_bit::loss(l,r,rows.drop_last())==charges::<P,S,T,C,D,U,A>(rel,l,r,rows.drop_last()));
            assert(shared_bit::loss(l,r,rows)==charges::<P,S,T,C,D,U,A>(rel,l,r,rows));
        }
        assert((if d==Some(Difference::Public) {w} else {0})+(if d==Some(Difference::Private) {w} else {0})
            <= if event.is_some() {w} else {0});
    }
}
}

pub mod interleaved_game;

extern crate self as joint_game;
#[path="../ideal-attestation/packet_environment.rs"]
pub mod packet_environment;
mod sealed {
    use crate::packet_environment::{PacketOracle, PacketPort, Wire, arguments::Arguments};
    use query_driver::{Address,Call};
    use vstd::prelude::*;
    include!(env!("V2_SEALED_SOURCE"));
}
pub mod scheduled;
mod interleaved_examples;
