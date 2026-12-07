//! Schedule the inherited protected receipt poll at one registered address.
use crate::{addressed::{self, Address}, experiment as e, joint, receipt_delivery as prediction};
use prediction::Stage;
use vstd::prelude::*;

verus! {

// The private request is the protected writer's genuine completion bit.
// The public counter advances even if the queue is empty or the poll fails.
pub type State = (e::State<()>,nat);
pub type Pair = (nat,nat);
pub open spec fn scheduled(owner:Address, pair:Pair) ->
    joint::World<State, ((),()), (), bool, Address>
{
    joint::ideal(
        |i:nat,a:Address,_:()| a==owner && prediction::observe(i,pair.0,pair.1)==Stage::Available,
        |queue:e::State<()>,done:bool,a:Address,enabled:bool,_:()|
            addressed::poll(queue,a,enabled && done),
        |i:nat,_:Address,_:bool,_:(),_:()| (i+1,()),
    )
}

pub proof fn authorization(owner:Address, pair:Pair, st:State, a:Address, done:bool)
    ensures ({
        let out=scheduled(owner,pair)(st,done,a,((),()));
        let k=addressed::key(owner);
        let due=a==owner && st.1>=pair.1 && done && st.0.0.awaiting_receipt.contains_key(k);
        &&& out.0.1==st.1+1 && out.1==()
        &&& out.2==if due {seq![addressed::reply(owner,st.0.0.awaiting_receipt[k].record)]} else {seq![]}
        &&& out.0.0==if due {
            (e::Protected{awaiting_receipt:st.0.0.awaiting_receipt.remove(k),..st.0.0},st.0.1)
        } else {st.0}
    }),
{}

pub type History = Seq<Seq<joint::PrivateReply>>;
pub type Command = spec_fn(History) -> Option<Address>;
pub type Truth = spec_fn(History) -> Stage;
pub type Writer = spec_fn(History) -> bool;

// Both arms use their own private return history. Other public observations
// and the environment tape are fixed in the policy for this component.
pub open spec fn run(owner:Address, pair:Option<Pair>, st:State, h:History,
    fuel:nat, command:Command, truth:Truth, done:Writer) -> (State,History)
    decreases fuel,
{
    if fuel==0 || command(h).is_none() { (st,h) } else {
        let a=command(h).unwrap();
        let (queue,_,replies)=match pair {
            Some(p)=>{let out=scheduled(owner,p)(st,done(h),a,((),())); (out.0.0,out.1,out.2)},
            None=>addressed::poll(st.0,a,a==owner && truth(h)==Stage::Available),
        };
        run(owner,pair,(queue,st.1+1),h.push(replies),(fuel-1) as nat,command,truth,done)
    }
}

pub open spec fn stages(owner:Address,queue:e::State<()>,h:History,fuel:nat,
    command:Command,truth:Truth) -> Seq<Stage>
    decreases fuel,
{
    if fuel==0 || command(h).is_none() { seq![] } else {
        let a=command(h).unwrap();
        let out=addressed::poll(queue,a,a==owner && truth(h)==Stage::Available);
        seq![truth(h)]+stages(owner,out.0,h.push(out.2),(fuel-1) as nat,command,truth)
    }
}

// Only charged at the first eligible addressed return. Other commands,
// missing entries and polls after delivery impose no readiness premise.
pub open spec fn ready(owner:Address,queue:e::State<()>,h:History,fuel:nat,
    command:Command,truth:Truth,done:Writer)->bool
    decreases fuel,
{
    if fuel==0 || command(h).is_none() { true } else {
        let a=command(h).unwrap();
        let enabled=a==owner && truth(h)==Stage::Available;
        let out=addressed::poll(queue,a,enabled);
        &&& (enabled && queue.0.awaiting_receipt.contains_key(addressed::key(a)) ==> done(h))
        &&& ready(owner,out.0,h.push(out.2),(fuel-1) as nat,command,truth,done)
    }
}

proof fn follows(owner:Address,p:Pair,st:State,h:History,b:nat,
    cmd:Command,t:Truth,d:Writer)
    requires ready(owner,st.0,h,b,cmd,t,d),
        forall|i:int| 0<=i<stages(owner,st.0,h,b,cmd,t).len() ==>
            (prediction::observe(st.1+i as nat,p.0,p.1)==Stage::Available) ==
            (stages(owner,st.0,h,b,cmd,t)[i]==Stage::Available),
    ensures run(owner,Some(p),st,h,b,cmd,t,d)==run(owner,None,st,h,b,cmd,t,d),
    decreases b,
{
    if b>0 && cmd(h).is_some() {
        let a=cmd(h).unwrap();
        let out=addressed::poll(st.0,a,a==owner && t(h)==Stage::Available);
        let tail=stages(owner,out.0,h.push(out.2),(b-1) as nat,cmd,t);
        let xs=stages(owner,st.0,h,b,cmd,t);
        assert(xs[0]==t(h));
        assert forall|i:int| 0<=i<tail.len() implies
            (prediction::observe(st.1+1+i as nat,p.0,p.1)==Stage::Available)==(tail[i]==Stage::Available) by {assert(xs[i+1]==tail[i]);}
        follows(owner,p,(out.0,st.1+1),h.push(out.2),(b-1) as nat,cmd,t,d);
    }
}

proof fn length(owner:Address,q:e::State<()>,h:History,b:nat,cmd:Command,t:Truth)
    ensures stages(owner,q,h,b,cmd,t).len()<=b, decreases b,
{
    if b>0 && cmd(h).is_some() {
        let a=cmd(h).unwrap();
        let out=addressed::poll(q,a,a==owner && t(h)==Stage::Available);
        length(owner,out.0,h.push(out.2),(b-1) as nat,cmd,t);
    }
}

pub proof fn matching_addressed_ticket(owner:Address,q:e::State<()>,b:nat,
    cmd:Command,t:Truth,d:Writer) -> (p:Pair)
    requires prediction::ordered(stages(owner,q,seq![],b,cmd,t)),ready(owner,q,seq![],b,cmd,t,d),
    ensures p.0<=p.1<=b, run(owner,Some(p),(q,0),seq![],b,cmd,t,d)==
                           run(owner,None,(q,0),seq![],b,cmd,t,d),
{
    let h=Seq::empty();
    length(owner,q,h,b,cmd,t);
    let p=prediction::thresholds(stages(owner,q,h,b,cmd,t),b);
    follows(owner,p,(q,0),h,b,cmd,t,d);
    p
}

// The ideal poll's public return is unit. When no other channel exposes
// writer status, only availability's first crossing affects these replies.
pub proof fn private_only_ticket(owner:Address,q:e::State<()>,b:nat,
    cmd:Command,t:Truth,d:Writer) -> (ticket:nat)
    requires prediction::ordered(stages(owner,q,seq![],b,cmd,t)),ready(owner,q,seq![],b,cmd,t,d),
    ensures ticket<=b, run(owner,Some((0,ticket)),(q,0),seq![],b,cmd,t,d)==
                       run(owner,None,(q,0),seq![],b,cmd,t,d),
{
    let h=Seq::empty();
    let xs=stages(owner,q,h,b,cmd,t);
    length(owner,q,h,b,cmd,t);
    let (w,a)=prediction::thresholds(xs,b);
    assert forall|i:int| 0<=i<xs.len() implies
        (prediction::observe(i as nat,0,a)==Stage::Available)==(xs[i]==Stage::Available) by {
        assert(prediction::observe(i as nat,w,a)==xs[i]);
    }
    follows(owner,(0,a),(q,0),h,b,cmd,t,d);
    a
}
}
