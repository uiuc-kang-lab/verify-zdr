use vstd::prelude::*;
use crate::{history,law,scalar,support};

verus! {
pub struct Trial {
    pub issued: Option<Seq<u8>>,
    pub observation: scalar::Observation,
    pub weight: nat,
}

pub open spec fn eligible(t:Trial)->bool {
    match t.issued {
        None=>true,
        Some(seed)=>scalar::original(t.observation)
            && seed==t.observation.a+t.observation.b+t.observation.c,
    }
}

pub open spec fn weight(xs:Seq<Trial>,unsupported_only:bool)->nat decreases xs.len() {
    if xs.len()==0 {0} else {
        let r=xs.last();
        let q=match r.issued {
            Some(bytes)=>if !unsupported_only || !support::supported(history::big_endian(bytes)) {r.weight} else {0},
            None=>0,
        };
        weight(xs.drop_last(),unsupported_only)+q
    }
}

// Conditioning is on any nonempty finite population of issued child inputs.
// Different rows may use different keys, counters, histories and weights.
pub proof fn no_repeated_blocks(xs:Seq<Trial>)
    requires forall|i:int| 0<=i<xs.len() && #[trigger] xs[i].weight>0 ==> eligible(xs[i]),
    ensures weight(xs,true)==0,
    decreases xs.len()
{
    if xs.len()>0 {
        let t=xs.last();let prev=xs.drop_last();
        assert forall|i:int| 0<=i<prev.len() && #[trigger] prev[i].weight>0 implies eligible(prev[i]) by {
            assert(prev[i]==xs[i]);
        }
        no_repeated_blocks(prev);
        if t.weight>0 && t.issued is Some {
            assert(t==xs[xs.len()-1]);scalar::source(t.observation);
        }
    }
}

// Compare the internal unsupported-seed event against all 2^384 source octets.
// Cross products express the difference even when the populations have different mass.
pub proof fn observable_seed_gap(xs:Seq<Trial>)
    requires weight(xs,false)>0,
        forall|i:int| 0<=i<xs.len() && #[trigger] xs[i].weight>0 ==> eligible(xs[i]),
    ensures weight(xs,true)==0,
        (law::alphabet()-support::total())*weight(xs,false)*support::b()*support::b()
              ==(3*support::b()-2)*law::alphabet()*weight(xs,false),
        (law::alphabet()-support::total())*weight(xs,false)>weight(xs,true)*law::alphabet(),
{
    no_repeated_blocks(xs);support::attained_distance();
    let b=support::b();let n=law::alphabet();let t=support::total();let w=weight(xs,false);
    assert((n-t)*w*b*b==(3*b-2)*n*w) by(nonlinear_arith) requires (n-t)*b*b==(3*b-2)*n;
    assert((n-t)*w>0) by(nonlinear_arith) requires n>t,w>0;
}
}
