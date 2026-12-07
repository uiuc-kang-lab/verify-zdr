//! Execute the ordered retry law on little-endian byte words.
use vstd::prelude::*;
use crate::{application as a, factor, joint_law, sampler, wide};
use roster::{probability::Population, product::rows};

verus! {
pub open spec fn words(t:Seq<Vec<u8>>) -> Seq<nat> {
    Seq::new(t.len(), |i:int| wide::value(t[i]@))
}

pub open spec fn encoded<X>(weights:Seq<Vec<u8>>, law:a::Law<X>, tape:Seq<Vec<u8>>) -> bool {
    &&& weights.len()==law.len()
    &&& forall|j:int| 0<=j<law.len() ==> wide::value(#[trigger] weights[j]@)==law[j].1
    &&& forall|j:int,k:int| 0<=j<law.len() && 0<=k<tape.len() ==> weights[j].len()==tape[k].len()
}

// Return the first accepted word's index as well as the row chosen by that word.
pub fn draw<X>(weights:&[Vec<u8>], tape:&[Vec<u8>], Ghost(law):Ghost<a::Law<X>>) -> (out:Option<(usize,usize)>)
    requires encoded(weights@,law,tape@),
    ensures match out {
        Some((k,j)) => k<tape.len() && j<law.len()
            && joint_law::first(sampler::mass(law),words(tape@))==Some(words(tape@)[k as int])
            && sampler::draw(law,words(tape@)[k as int])==Some(law[j as int].0)
            && forall|i:int| 0<=i<k ==> words(tape@)[i]>=sampler::mass(law),
        None => joint_law::first(sampler::mass(law),words(tape@)).is_none()
    },
{
    let ghost ranks=words(tape@);
    let ghost bound=sampler::mass(law);
    let mut k=0usize;
    proof { assert(ranks.skip(0) =~= ranks); }
    while k<tape.len()
        invariant ranks==words(tape@), ranks.len()==tape.len(), bound==sampler::mass(law), k<=tape.len(), encoded(weights@,law,tape@),
            joint_law::first(bound,ranks)==joint_law::first(bound,ranks.skip(k as int)),
            forall|i:int| 0<=i<k ==> ranks[i]>=bound,
        decreases tape.len()-k,
    {
        let word=&tape[k];
        proof {
            assert forall|j:int| 0<=j<law.len() implies {
                let row=#[trigger] weights@[j]; row.len()==word.len() && wide::value(row@)==law[j].1
            } by {}
            assert(ranks.skip(k as int)[0]==ranks[k as int]);
            assert(ranks.skip(k as int).skip(1) =~= ranks.skip(k as int+1));
            sampler::extent(law,ranks[k as int]);
        }
        if let Some(j)=wide::select::<X>(weights,word,Ghost(law)) {
            return Some((k,j));
        }
        k+=1;
    }
    None
}

pub open spec fn ticket(p:Population,x:Seq<Vec<u8>>,y:Seq<Vec<u8>>) -> Option<nat> {
    match (joint_law::first(joint_law::bound(p),words(x)),joint_law::first(rows::width(p),words(y))) {
        (Some(c),Some(k))=>factor::select_ticket(p,c,k),
        _=>None,
    }
}

// The coordinate remains an arbitrary-width borrowed word. Subsequent attempts are untouched.
pub fn worker<'a>(weights:&[Vec<u8>], context:&[Vec<u8>], limit:&[Vec<u8>], keys:&'a [Vec<u8>],
    Ghost(p):Ghost<Population>) -> (out:Option<factor::Pick<'a>>)
    requires encoded(weights@,factor::contexts(p,p.contexts),context@),
        encoded(limit@,seq![(0nat,rows::width(p))],keys@),
    ensures match out {
        Some(v)=> v.context<p.contexts &&
            joint_law::first(rows::width(p),words(keys@))==Some(wide::value(v.coordinate@)) &&
            ticket(p,context@,keys@)==Some(v.context as nat*rows::width(p)+wide::value(v.coordinate@)),
        None=>ticket(p,context@,keys@).is_none(),
    },
{
    let ghost contexts=factor::contexts(p,p.contexts);
    let (_,j)=draw::<nat>(weights,context,Ghost(contexts))?;
    let ghost bounds=seq![(0nat,rows::width(p))];
    proof {assert(bounds.drop_last().len()==0);}
    let (k,_)=draw::<nat>(limit,keys,Ghost(bounds))?;
    proof { sampler::extent(bounds,words(keys@)[k as int]); }
    Some(factor::Pick {context:j,coordinate:keys[k].as_slice()})
}
}
