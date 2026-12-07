//! Classify the first difference of the original joint trial at its reached states.
use vstd::prelude::*;
use confined_boundary::noise_nk::Primitives;
use crate::{joint as g, port, routing as r, schedule as s, session_routing as route, workers as w};
use g::shared_bit as b;

verus! {

pub type Public<X> = (s::Public,X);
pub type World<S,C,X,U> = g::World<S,C,Public<X>,U,s::Action>;
pub type Pair<S,R,C,T,X,U> = g::Pair<S,R,C,T,Public<X>,U,s::Action>;

// This evidence is used only for classifying a completed step. It is never
// supplied to a world, environment or host.
pub struct ReadEvidence {
    pub left: route::Event, pub right: route::Event, pub workers: w::Workers, pub rows: w::Rows,
}
pub type Evidence<S,R,C,T,U> = spec_fn(S,R,U,s::Action,C,T) -> Option<ReadEvidence>;

pub open spec fn published(event: route::Event) -> s::Public {
    let (k,reply) = event;
    let q = r::Read { address:k.socket as nat, budget:k.budget as nat };
    s::Public::Read(q,port::result(k,Some(reply)).unwrap_or(r::Answer::Absent))
}

pub proof fn port_read<P: crate::forward::PublicPort<Command=port::Command,Reply=port::Reply>, D: confined_boundary::effects::Hash>(
    state:crate::network_ideal::State<P>, idx:Seq<crate::addressed::Address>, rules:crate::offer_buffer::Rules,
    q:r::Read, k:port::Read, input:g::Bytes, coin:crate::network_ideal::Coin,
)
    requires port::query(state.1.0,q)==Some(k),
    ensures ({
        let raw=P::transition(state.0.1,port::Command::Fragment(k));
        let (next,public,private)=crate::network_ideal::world::<P,D>(idx,port::generator::<P>(rules))(state,input,s::Action::Read(q),coin);
        &&& public==published((k,raw.1)) && private.len()==0
        &&& next.0.1==raw.0 && next.0.0==state.0.0
    }),
{ port::representable(state.1.0,q); }

pub open spec fn covered<P: Primitives>(e: ReadEvidence, action: s::Action, a: s::Public, b: s::Public) -> bool {
    let k = e.left.0;
    &&& k == e.right.0 && (k.phase==3 || k.phase==4)
    &&& action == s::Action::Read(r::Read { address:k.socket as nat, budget:k.budget as nat })
    &&& a == published(e.left) && b == published(e.right)
    &&& e.workers.len() == e.rows.len()
    &&& route::attributed::<P>(e.left,e.workers,e.rows) && route::attributed::<P>(e.right,e.workers,e.rows)
}

pub proof fn unequal_read<P: Primitives>(e: ReadEvidence, action: s::Action, a: s::Public, b: s::Public)
    requires covered::<P>(e,action,a,b), a!=b,
    ensures ({
        let k = e.left.0;
        let l = port::result(k,Some(e.left.1)); let r = port::result(k,Some(e.right.1));
        &&& l.is_none() != r.is_none()
        &&& l.is_none() ==> e.left.1 == port::Reply::Fragment(k,port::Part::Pending) && r != Some(r::Answer::Absent)
        &&& r.is_none() ==> e.right.1 == port::Reply::Fragment(k,port::Part::Pending) && l != Some(r::Answer::Absent)
    }),
{}

pub enum Charge { SideObservation, LeftPending, RightPending, OtherPublic, Private }

pub open spec fn reached<P: Primitives,X>(
    action: s::Action, left: g::Round<Public<X>>, right: g::Round<Public<X>>, evidence: Option<ReadEvidence>
) -> Option<Charge> {
    if left.public.1 != right.public.1 { Some(Charge::SideObservation) }
    else if left.public.0 != right.public.0 {
        match evidence {
            Some(e) if covered::<P>(e,action,left.public.0,right.public.0) => {
                if e.left.1 == port::Reply::Fragment(e.left.0,port::Part::Pending) {
                    Some(Charge::LeftPending)
                } else { Some(Charge::RightPending) }
            },
            _ => Some(Charge::OtherPublic),
        }
    } else if left.private != right.private { Some(Charge::Private) }
    else { None }
}

pub proof fn pending<P: Primitives,X>(action:s::Action, a:g::Round<Public<X>>, b:g::Round<Public<X>>, e:Option<ReadEvidence>)
    ensures ({
        let c = reached::<P,X>(action,a,b,e);
        let x = e.unwrap(); let k = x.left.0;
        &&& (c==Some(Charge::LeftPending) || c==Some(Charge::RightPending)) ==> {
            &&& e.is_some() && covered::<P>(x,action,a.public.0,b.public.0) && a.public.1==b.public.1
            &&& c==Some(Charge::LeftPending) ==> port::result(k,Some(x.left.1)).is_none() && port::result(k,Some(x.right.1)).is_some()
            &&& c==Some(Charge::RightPending) ==> port::result(k,Some(x.right.1)).is_none() && port::result(k,Some(x.left.1)).is_some()
        }
    }),
{
    if let Some(x)=e {
        if covered::<P>(x,action,a.public.0,b.public.0) && a.public.0!=b.public.0 {
            unequal_read::<P>(x,action,a.public.0,b.public.0);
        }
    }
}

pub open spec fn first<P: Primitives,S,R,C,T,X,U>(
    left:World<S,C,X,U>, right:World<R,T,X,U>, evidence:Evidence<S,R,C,T,U>,
    env:g::Env<Public<X>,U>, host:g::Host<Public<X>,s::Action>, l:S, r:R, h:g::History<Public<X>>, lc:Seq<C>, rc:Seq<T>
) -> Option<Charge>
    decreases lc.len(),
{
    if lc.len()==0 || rc.len()==0 { None } else {
        match env(h) {
            None => None,
            Some(cmd) => {
                let act=host(g::host_history(h),cmd.1);
                let (nl,x)=g::advance(left,host,l,h,cmd,lc[0]);
                let (nr,y)=g::advance(right,host,r,h,cmd,rc[0]);
                let c=reached::<P,X>(act,x,y,evidence(l,r,cmd.0,act,lc[0],rc[0]));
                if c.is_some() { c } else { first::<P,S,R,C,T,X,U>(left,right,evidence,env,host,nl,nr,h.push(x),lc.skip(1),rc.skip(1)) }
            }
        }
    }
}

pub open spec fn kind(c:Option<Charge>) -> Option<g::Difference> {
    match c { None=>None,Some(Charge::Private)=>Some(g::Difference::Private),_=>Some(g::Difference::Public) }
}

pub proof fn exact<P: Primitives,S,R,C,T,X,U>(
    left:World<S,C,X,U>, right:World<R,T,X,U>, evidence:Evidence<S,R,C,T,U>,
    env:g::Env<Public<X>,U>, host:g::Host<Public<X>,s::Action>, l:S, r:R, h:g::History<Public<X>>, lc:Seq<C>, rc:Seq<T>
)
    ensures kind(first::<P,S,R,C,T,X,U>(left,right,evidence,env,host,l,r,h,lc,rc)) == g::first(left,right,env,host,l,r,h,lc,rc),
    decreases lc.len(),
{
    if lc.len()>0 && rc.len()>0 {
        if let Some(cmd)=env(h) {
            let (nl,x)=g::advance(left,host,l,h,cmd,lc[0]); let (nr,y)=g::advance(right,host,r,h,cmd,rc[0]);
            if x.public==y.public && x.private==y.private {
                exact::<P,S,R,C,T,X,U>(left,right,evidence,env,host,nl,nr,h.push(x),lc.skip(1),rc.skip(1));
            }
        }
    }
}

pub proof fn application<P: Primitives,S,R,C,T,X,U>(
    left:World<S,C,X,U>, right:World<R,T,X,U>, evidence:Evidence<S,R,C,T,U>, law:Seq<(Pair<S,R,C,T,X,U>,nat)>
)
    ensures ({
        let charge=|p:Pair<S,R,C,T,X,U>|first::<P,S,R,C,T,X,U>(left,right,evidence,p.env,p.host,p.left,p.right,seq![],g::ltrial(p).tape,g::rtrial(p).tape);
        let loss=b::passes(law,|p|charge(p).is_some());
        let x=b::accepts(left,g::pushforward(law,|p|g::ltrial(p)));
        let y=b::accepts(right,g::pushforward(law,|p|g::rtrial(p)));
        &&& loss==b::loss(left,right,law)
        &&& x<=y+loss && y<=x+loss
    }),
    decreases law.len(),
{
    if law.len()>0 {
        let p=law.last().0;
        exact::<P,S,R,C,T,X,U>(left,right,evidence,p.env,p.host,p.left,p.right,seq![],g::ltrial(p).tape,g::rtrial(p).tape);
        application::<P,S,R,C,T,X,U>(left,right,evidence,law.drop_last());
    }
    g::joint_bound(left,right,law);
}

pub open spec fn charged<P:Primitives,S,R,C,T,X,U>(left:World<S,C,X,U>,right:World<R,T,X,U>,
    evidence:Evidence<S,R,C,T,U>,law:Seq<(Pair<S,R,C,T,X,U>,nat)>) -> nat {
    let charge=|p:Pair<S,R,C,T,X,U>|first::<P,S,R,C,T,X,U>(left,right,evidence,p.env,p.host,p.left,p.right,seq![],g::ltrial(p).tape,g::rtrial(p).tape);
    b::passes(law,|p|charge(p).is_some())
}

pub type Trial<S,C,X,U> = g::Trial<S,C,Public<X>,U,s::Action>;
pub type Law<A> = Seq<(A,nat)>;

proof fn transfer<S,C,X,U>(world:World<S,C,X,U>, left:Law<Trial<S,C,X,U>>, right:Law<Trial<S,C,X,U>>)
    requires b::identical_law(left,right),
    ensures b::accepts(world,left)==b::accepts(world,right),
{
    let test=|t:Trial<S,C,X,U>| (t.test)(g::run(world,t.env,t.host,t.state,seq![],t.tape));
    assert((|t:Trial<S,C,X,U>|if test(t){1nat}else{0nat}) =~= (|t|g::bit(world,t)));
    assert(b::passes(left,test)==b::passes(right,test));
}

// The two couplings are within-arm. Between their packet worlds only the
// acceptance gap is bounded; their ciphertexts may differ at the first send.
pub proof fn reduction<P:Primitives,S,R,G,C,T,K,X,U>(
    deployed:World<S,C,X,U>, ideal:World<R,T,X,U>, packet0:World<G,K,X,U>, packet1:World<G,K,X,U>,
    actual:Law<Trial<S,C,X,U>>, simulated:Law<Trial<R,T,X,U>>, common:Law<Trial<G,K,X,U>>,
    left:Law<Pair<S,G,C,K,X,U>>, right:Law<Pair<R,G,T,K,X,U>>,
    lcert:Evidence<S,G,C,K,U>, rcert:Evidence<R,G,T,K,U>, eps:nat,
)
    requires b::identical_law(actual,g::pushforward(left,|p|g::ltrial(p))),
        b::identical_law(simulated,g::pushforward(right,|p|g::ltrial(p))),
        b::identical_law(common,g::pushforward(left,|p|g::rtrial(p))),
        b::identical_law(common,g::pushforward(right,|p|g::rtrial(p))),
        b::accepts(packet0,common)<=b::accepts(packet1,common)+eps,
        b::accepts(packet1,common)<=b::accepts(packet0,common)+eps,
    ensures ({
        let cost=charged::<P,S,G,C,K,X,U>(deployed,packet0,lcert,left)+eps+charged::<P,R,G,T,K,X,U>(ideal,packet1,rcert,right);
        let a=b::accepts(deployed,actual); let b=b::accepts(ideal,simulated);
        a<=b+cost && b<=a+cost
    }),
{
    application::<P,S,G,C,K,X,U>(deployed,packet0,lcert,left);
    application::<P,R,G,T,K,X,U>(ideal,packet1,rcert,right);
    transfer(deployed,actual,g::pushforward(left,|p|g::ltrial(p)));
    transfer(ideal,simulated,g::pushforward(right,|p|g::ltrial(p)));
    transfer(packet0,common,g::pushforward(left,|p|g::rtrial(p)));
    transfer(packet1,common,g::pushforward(right,|p|g::rtrial(p)));
}
}
