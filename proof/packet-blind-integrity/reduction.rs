use vstd::prelude::*;
use crate::blind::*;
verus! {

pub type After=spec_fn(Seq<nat>,Seq<bool>,Candidate)->bool;
pub type End=spec_fn(Seq<bool>)->bool;

pub open spec fn event(m:nat,h:Offset,observer:Observer,history:Seq<bool>,q:nat,s:Seq<nat>)->bool {
    play(m,s,h,observer,history,q,|_,_,_|true,|_|false,true)
}

// The reduction uses only the first 32 bytes of block zero, once per valid
// verification until first acceptance (repeat queries are permitted).
pub open spec fn run(m:nat,s:Seq<nat>,h:Offset,observer:Observer,history:Seq<bool>,q:nat)
    ->(bool,nat) decreases q {
    if q==0 || observer(history).is_none() { (false,0) }
    else {
        let c=observer(history).unwrap();
        let issue=c.nonce<s.len() && c.tag.is_some();
        if issue && accepts(m,s,h,c) { (true,1) } else {
            let tail=run(m,s,h,observer,history.push(false),(q-1) as nat);
            (tail.0,tail.1+(if issue { 1nat } else { 0nat }))
        }
    }
}
pub proof fn first_success(m:nat,s:Seq<nat>,h:Offset,observer:Observer,history:Seq<bool>,q:nat,
    after:After,terminal:End)
    ensures run(m,s,h,observer,history,q).0==event(m,h,observer,history,q,s),
        run(m,s,h,observer,history,q).1<=q,
        changed(m,h,observer,history,q,after,terminal)(s)>0 ==> run(m,s,h,observer,history,q).0,
        !play(m,s,h,observer,history,q,|_,_,_|true,|_|false,false),
    decreases q {
    if q>0 && observer(history).is_some() {
        first_success(m,s,h,observer,history.push(false),(q-1) as nat,after,terminal);
    }
}

pub struct Instance {
    pub observer: Observer,
    pub history: Seq<bool>,
    pub offset: Offset,
    pub pads: Seq<nat>,
    pub after: After,
    pub terminal: End,
}
pub open spec fn local_vote(m:nat,q:nat,z:Instance,active:bool)->nat {
    if play(m,z.pads,z.offset,z.observer,z.history,q,z.after,z.terminal,active) {1} else {0}
}
pub open spec fn successful(m:nat,q:nat,z:Instance)->nat {
    if run(m,z.pads,z.offset,z.observer,z.history,q).0 {1} else {0}
}

pub proof fn before_success(m:nat,q:nat,keys:nat,source:spec_fn(nat)->Instance)
    ensures ({
        let voting=|i:nat|local_vote(m,q,source(i),true);
        let rejecting=|i:nat|local_vote(m,q,source(i),false);
        let counting=|i:nat|successful(m,q,source(i));
        sum(keys,voting)<=sum(keys,rejecting)+sum(keys,counting) &&
        sum(keys,rejecting)<=sum(keys,voting)+sum(keys,counting)
    }) {
    let voting=|i:nat|local_vote(m,q,source(i),true);
    let rejecting=|i:nat|local_vote(m,q,source(i),false);
    let counting=|i:nat|successful(m,q,source(i));
    assert forall|i:nat| #[trigger] voting(i)<=rejecting(i)+counting(i) &&
         rejecting(i)<=voting(i)+counting(i) by {
        let z=source(i); first_success(m,z.pads,z.offset,z.observer,z.history,q,z.after,z.terminal);
    }
    sum_bound(keys,voting,rejecting,counting); sum_bound(keys,rejecting,voting,counting);
}

pub struct Frozen { pub h:Offset, pub observer:Observer, pub history:Seq<bool> }

// Each ticket b fixes public/independent observer coins and all multipliers.
// The pad table is freshly uniform independently conditional on that ticket.
pub open spec fn branch_hits(m:nat,n:nat,q:nat,z:Frozen)->nat {
    mass(m,n,Seq::empty(),changed(m,z.h,z.observer,z.history,q,|_,_,_|true,|_|false))
}
pub proof fn ideal(m:nat,n:nat,q:nat,base:nat,z:spec_fn(nat)->Frozen)
    requires m>0,
    ensures m*sum(base,|i:nat|branch_hits(m,n,q,z(i)))<=q*(base*size(m,n)) {
    let f=|i:nat|branch_hits(m,n,q,z(i));
    assert forall|i:nat| i<base implies m*#[trigger] f(i)<=q*size(m,n) by {
        let k=z(i); blind_bound(m,n,k.h,k.observer,k.history,q,|_,_,_|true,|_|false);
    }
    scale_sum(base,m,f,q*size(m,n));
    assert(base*(q*size(m,n))==q*(base*size(m,n))) by(nonlinear_arith);
}

// The one computational premise compares this specific first-success tester
// on a uniformly keyed block-zero oracle and a truly random function. Use
// t/den in either orientation of the original signed guessing bound.
pub proof fn transfer(m:nat,n:nat,q:nat,keys:nat,base:nat,source:spec_fn(nat)->Instance,
    z:spec_fn(nat)->Frozen,t:nat,den:nat)
    requires m>0,keys>0,base>0,den>0,
        ({
            let ideal_weight=base*size(m,n);
            let real_hits=sum(keys,|i:nat|successful(m,q,source(i)));
            let ideal_hits=sum(base,|i:nat|branch_hits(m,n,q,z(i)));
            den*ideal_weight*real_hits <= den*keys*ideal_hits + t*keys*ideal_weight
        }),
    ensures ({
        let a=sum(keys,|i:nat|local_vote(m,q,source(i),true));
        let b=sum(keys,|i:nat|local_vote(m,q,source(i),false));
        den*m*a <= den*m*b + (m*t+den*q)*keys &&
        den*m*b <= den*m*a + (m*t+den*q)*keys
    }) {
    before_success(m,q,keys,source); ideal(m,n,q,base,z); positive(m,n);
    let w=base*size(m,n); let rh=sum(keys,|i:nat|successful(m,q,source(i)));
    let ih=sum(base,|i:nat|branch_hits(m,n,q,z(i)));
    let a=sum(keys,|i:nat|local_vote(m,q,source(i),true));
    let b=sum(keys,|i:nat|local_vote(m,q,source(i),false));
    assert(w>0) by(nonlinear_arith) requires base>0,size(m,n)>0,w==base*size(m,n);
    assert(den*m*rh <= (m*t+den*q)*keys) by(nonlinear_arith)
        requires w>0,m>0, den*w*rh<=den*keys*ih+t*keys*w, m*ih<=q*w;
    assert(den*m*a<=den*m*b+(m*t+den*q)*keys && den*m*b<=den*m*a+(m*t+den*q)*keys) by(nonlinear_arith)
        requires a<=b+rh,b<=a+rh,den*m*rh<=(m*t+den*q)*keys;
}
pub proof fn positive(m:nat,n:nat) requires m>0, ensures size(m,n)>0, decreases n {
    if n>0 {positive(m,(n-1) as nat);
        assert(m*size(m,(n-1) as nat)>0) by(nonlinear_arith) requires m>0,size(m,(n-1) as nat)>0;}
}
}
