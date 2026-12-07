use vstd::prelude::*;
use crate::{history,support};

verus! {
pub struct Observation {
    pub v:nat,
    pub encrypt:spec_fn(nat)->nat,
    pub decrypt:spec_fn(nat)->nat,
    pub a:Seq<u8>, pub b:Seq<u8>, pub c:Seq<u8>,
}

pub open spec fn original(o:Observation) -> bool {
    &&& o.v<support::b()
    &&& forall|n:nat| n<support::b() ==> #[trigger] (o.encrypt)(n)<support::b()
        && (o.decrypt)((o.encrypt)(n))==n
    &&& o.a.len()==16 && o.b.len()==16 && o.c.len()==16
    &&& history::big_endian(o.a)==(o.encrypt)(support::ctr(o.v,1))
    &&& history::big_endian(o.b)==(o.encrypt)(support::ctr(o.v,2))
    &&& history::big_endian(o.c)==(o.encrypt)(support::ctr(o.v,3))
}

// The concrete inverse is certified for the parent's exact forward function on
// 128 independent bits and 1,920 independent fixed schedule bits.
pub proof fn source(o:Observation)
    requires original(o)
    ensures support::supported(history::big_endian(o.a+o.b+o.c)),
            history::big_endian(o.a+o.b+o.c)>=support::b()+2
{
    let f=o.encrypt;
    assert forall|x:nat,y:nat| #![trigger f(x), f(y)]
        x<support::b() && y<support::b() && f(x)==f(y) implies x==y by {
        assert((o.decrypt)(f(x))==x && (o.decrypt)(f(y))==y);
    }
    support::source_bytes(o.v,f,o.a,o.b,o.c);
    let t=support::blocks(o.v,f);assert(support::good(t));
    support::concatenation(o.a,o.b);support::concatenation(o.a+o.b,o.c);
    assert(history::radix(16)==support::b()) by(compute);
    if t.a>0 {
        assert((t.a*support::b()+t.b)*support::b()+t.c>=support::b()+2) by(nonlinear_arith)
            requires t.a>0,support::b()>2;
    } else if t.b==1 {
        assert(t.c>=2);
    } else {
        assert(t.b>=2);
        assert(t.b*support::b()+t.c>=support::b()+2) by(nonlinear_arith)
            requires t.b>=2,support::b()>2;
    }
}

pub open spec fn reached(h:Seq<history::Draw>, obs:spec_fn(int)->Observation) -> bool {
    history::valid(h) && forall|i:int| 0<=i<h.len() ==> match #[trigger] h[i] {
        history::Draw::Imported(bytes) => {
            let o=obs(i); original(o) && bytes==o.a+o.b+o.c
        }, _=>true,
    }
}

pub proof fn stopped(h:Seq<history::Draw>, obs:spec_fn(int)->Observation)
    requires reached(h,obs)
    ensures history::attempts(h)<=100,
        match history::replay(h) {
            history::Outcome::Waiting(k)=>k==h.len() && k<=99,
            history::Outcome::Unscaled(i)=>0<=i<100 && history::attempts(h)==i+1,
            history::Outcome::Scale(i,n)=>0<=i<99 && history::attempts(h)==i+1
                && support::b()+2<=n<history::prime() && support::supported(n),
        }
{
    assert forall|i:int| 0<=i<h.len() implies match #[trigger] h[i] {
        history::Draw::Imported(bytes)=>support::supported(history::big_endian(bytes))
            && history::big_endian(bytes)>=support::b()+2, _=>true,
    } by { if let history::Draw::Imported(_) = h[i] { source(obs(i)); } }
    support::returning_attempts(h);
    history::exact_first_return(h);
}
}
