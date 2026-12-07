pub mod candidate_link {
use super::{Wire,clean,admissible,Value,Input};
use crate::blind::{Offset,Observer,Candidate};
use crate::tester_work::{domain,totals,spent,bounded};
use crate::reduction::run;
use crate::wire::{parsed,modulus};
use vstd::prelude::*;
verus! {
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Family {First,Second,Response}
pub open spec fn role(f:Family)->Input {
    match f {Family::First=>Input::ResponderFlight, Family::Second=>Input::InitiatorFinish,
        Family::Response=>Input::InitiatorReceive}
}
pub open spec fn maximum(f:Family)->nat {if f==Family::Response{61466}else{16}}
pub open spec fn associated(f:Family)->nat {if f==Family::Response{0}else{32}}

// Each reached comparison comes from a selected wire in the original public
// invocation list of its own intermediate game. Copies of a bound input in
// a reduction may select the same row again. AD is the game's actual AD.
pub struct Selected {pub log:Seq<Wire>,pub at:nat,pub ad:Seq<u8>}
pub open spec fn belongs(f:Family,r:Selected)->bool {
    r.at<r.log.len() && clean(r.log) && r.log[r.at as int].call.channel==role(f)
       && r.ad.len()==associated(f)
}
pub open spec fn parse(r:Selected)->Candidate {
    match r.log[r.at as int].body {
        Value::Peer(_,payload)=>parsed(0,r.ad,payload),
        Value::Receive(counter,payload)=>parsed(4294967296nat*(counter as nat),r.ad,payload),
        _=>parsed(0,r.ad,Seq::empty()),
    }
}
pub proof fn sizes(f:Family,r:Selected)
    requires belongs(f,r),
    ensures parse(r).tag.is_some(),parse(r).text.len()+16<=maximum(f),parse(r).ad.len()==associated(f),
        parse(r).nonce<crate::primitive::nonces() {
    let w=r.log[r.at as int];assert(admissible(w));
    if let Value::Receive(x,_)=w.body {
        assert(4294967296nat*(x as nat)<crate::primitive::nonces()) by(nonlinear_arith)
            requires (x as nat)<18446744073709551616nat,crate::primitive::nonces()==79228162514264337593543950336nat;
    }
}
pub type Selection=spec_fn(Seq<bool>)->Option<Selected>;
pub open spec fn observer(p:Selection)->Observer {
    |hist:Seq<bool>|match p(hist) {Some(r)=>Some(parse(r)),None=>None}
}
pub open spec fn reached(f:Family,p:Selection,hist:Seq<bool>,q:nat)->bool decreases q {
    q==0 || p(hist).is_none() || (belongs(f,p(hist).unwrap()) && reached(f,p,hist.push(false),(q-1) as nat))
}
pub proof fn prefix(f:Family,p:Selection,hist:Seq<bool>,q:nat)
    requires reached(f,p,hist,q),
    ensures domain(observer(p),hist,q,maximum(f),associated(f)),decreases q {
    if q>0 && p(hist).is_some() {sizes(f,p(hist).unwrap());prefix(f,p,hist.push(false),(q-1) as nat);}
}
pub proof fn charged(f:Family,p:Selection,hist:Seq<bool>,q:nat,s:Seq<nat>,h:Offset)
    requires reached(f,p,hist,q),
    ensures ({
        let w=spent(modulus(),s,h,observer(p),hist,q);let q0=w.queries;
        &&& q0==run(modulus(),s,h,observer(p),hist,q).1
        &&& q0<=w.attempts<=q && w.wire<=q0*maximum(f) && w.ad<=q0*associated(f)
        &&& w.mac_blocks<=q0*(if f==Family::Response{3842nat}else{3nat})
    }) {
    prefix(f,p,hist,q);totals(modulus(),s,h,observer(p),hist,q,maximum(f),associated(f));
    crate::tester_work::selected();
}
}
}
