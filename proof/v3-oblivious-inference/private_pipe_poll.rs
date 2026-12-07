//! One availability event controls all private byte reads on a retained pipe.
use vstd::prelude::*;
mod receipt_poll;
use receipt_poll::{Cut,Evidence,agrees,ambiguous,covered,matching_ticket,next_ticket,step};

verus! {

pub type History = Seq<Seq<u8>>;
pub type Reader = spec_fn(History) -> Option<nat>;
pub type Ready = spec_fn(History) -> bool;
pub type View = spec_fn(History) -> Evidence;

pub open spec fn read(body: Seq<u8>, pos: nat, capacity: nat, available: bool) -> Seq<u8> {
    let end=if pos+capacity<body.len() { pos+capacity } else { body.len() };
    if available { body.subrange(pos as int,end as int) } else { Seq::empty() }
}

pub open spec fn cuts(body:Seq<u8>,pos:nat,h:History,fuel:nat,policy:Reader,ready:Ready,view:View)
    -> Seq<Cut>
    decreases fuel,
{
    if fuel==0 || policy(h).is_none() { Seq::empty() } else {
        let available=ready(h);
        let chunk=read(body,pos,policy(h).unwrap(),available);
        seq![Cut { view:view(h), actual:available }] +
            cuts(body,pos+chunk.len(),h.push(chunk),(fuel-1) as nat,policy,ready,view)
    }
}

pub open spec fn run(body:Seq<u8>,pos:nat,h:History,fuel:nat,policy:Reader,
                     ready:Ready,view:View,ticket:Option<nat>,done:bool) -> History
    decreases fuel,
{
    if fuel==0 || policy(h).is_none() { h } else {
        let available=match ticket { None => ready(h), Some(t) => step(done,t,view(h)) };
        let next=match ticket { None => None, Some(t) => Some(next_ticket(t,view(h))) };
        let chunk=read(body,pos,policy(h).unwrap(),available);
        run(body,pos+chunk.len(),h.push(chunk),(fuel-1) as nat,policy,ready,view,next,available)
    }
}

proof fn transfer(body:Seq<u8>,pos:nat,h:History,fuel:nat,policy:Reader,
                  ready:Ready,view:View,t:nat,done:bool)
    requires agrees(done,t,cuts(body,pos,h,fuel,policy,ready,view)),
    ensures run(body,pos,h,fuel,policy,ready,view,Some(t),done)==
            run(body,pos,h,fuel,policy,ready,view,None,done),
    decreases fuel,
{
    if fuel>0 && policy(h).is_some() {
        let available=ready(h);
        let chunk=read(body,pos,policy(h).unwrap(),available);
        let tail=cuts(body,pos+chunk.len(),h.push(chunk),(fuel-1) as nat,policy,ready,view);
        let xs=cuts(body,pos,h,fuel,policy,ready,view);
        assert(xs.drop_first() =~= tail);
        assert(xs[0].actual==available && xs[0].view==view(h));
        transfer(body,pos+chunk.len(),h.push(chunk),(fuel-1) as nat,policy,ready,view,
                 next_ticket(t,view(h)),available);
    }
}

pub proof fn matching_pipe_ticket(body:Seq<u8>,fuel:nat,policy:Reader,
                                    ready:Ready,view:View,budget:nat) -> (t:nat)
    requires ({
        let xs=cuts(body,0,Seq::empty(),fuel,policy,ready,view);
        covered(false,xs) && ambiguous(xs)<=budget
    }),
    ensures t<=budget,
            run(body,0,Seq::empty(),fuel,policy,ready,view,Some(t),false)==
            run(body,0,Seq::empty(),fuel,policy,ready,view,None,false),
{
    let h=Seq::empty();
    let t=matching_ticket(false,cuts(body,0,h,fuel,policy,ready,view));
    transfer(body,0,h,fuel,policy,ready,view,t,false);
    t
}

}
