pub mod ring_capacity {
use super::*;
use bounded::{Lane,Outcome};
use cursor::Input;
use observer::{Local,Notice,Route};
verus! {
pub enum Space { Full, ShortOutput }
pub enum Attempt { Forward(Outcome,usize), Resource(Space) }
// On constrained storage this is an actual mutable attempt. A successful operation
// has already been applied. A resource return has performed zero copy iterations.
pub fn try_one(lane:&mut Lane,input:&Input,out:&mut[u8],Ghost(l):Ghost<Local>)->(a:Attempt)
    requires old(lane).holds(l),
    ensures match a {
        Attempt::Forward(o,n)=>!(o is NoRoom || o is ShortOutput),
        Attempt::Resource(s)=>{let token=input.notice();let t=observer::route(token);
            &&& *final(lane)==*old(lane) && final(out)@==old(out)@
            &&& t==old(lane).owner() && observer::recover(l,token).is_some()
            &&& match s{
                Space::Full=>token is Commit && token->Commit_1.len()+bounded::backlog(l).len()>old(lane).capacity(),
                Space::ShortOutput=>token is Read && token->Read_1>old(out).len()
            }
        }
    },
{
    let (o,n)=lane.apply(input,out,Ghost(l));
    match o {
        Outcome::NoRoom=>{assert(n==0);Attempt::Resource(Space::Full)},
        Outcome::ShortOutput=>{assert(n==0);Attempt::Resource(Space::ShortOutput)},
        _=>Attempt::Forward(o,n),
    }
}
// If a reached resource failure has an arbitrary fallback vote, only the failed
// source-ticket mass can change the ordinary two-oriented physical acceptance.
pub proof fn fallback<T>(l:Law<T>,failed:spec_fn(T)->Option<Space>,ordinary:spec_fn(T)->bool,
    answer:spec_fn(T)->bool)
    requires forall|i:int|0<=i<l.len() && (#[trigger]l[i]).1>0 && failed(l[i].0).is_none() ==> answer(l[i].0)==ordinary(l[i].0),
    ensures ({let a=stopped_public_law::yes(l,ordinary);let c=stopped_public_law::yes(l,answer);
        let bad=stopped_public_law::yes(l,|x:T|failed(x).is_some());
        c<=a+bad && a<=c+bad && bad<=weight(l)}),decreases l.len(),
{
    if l.len()>0{
        let p=l.drop_last();let (x,n)=l.last();assert(l[l.len()-1]==(x,n));
        assert forall|i:int|0<=i<p.len() && (#[trigger]p[i]).1>0 && failed(p[i].0).is_none()
            implies answer(p[i].0)==ordinary(p[i].0) by {assert(p[i]==l[i]);}
        fallback(p,failed,ordinary,answer);
        schedule_loss::add_vote(l,ordinary);schedule_loss::add_vote(l,answer);
        schedule_loss::add_vote(l,|x:T|failed(x).is_some());
        if n==0 || failed(x).is_some() {}else{assert(answer(x)==ordinary(x));}
    }
}
}
}
