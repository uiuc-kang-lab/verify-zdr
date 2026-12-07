//! Independent weighted context and ticket-coordinate ranks for each roster worker.
use vstd::prelude::*;
use roster::{finite,probability::Population,product::rows as r,support,workers as w};
use crate::{application as a,joint as g,population as pop,sampler,wide};
verus! {
pub open spec fn contexts(p:Population,n:nat)->a::Law<nat> {
    Seq::new(n,|i:int|(i as nat,(p.weight)(i as nat)))
}
proof fn context_prefix(p:Population,n:nat)
    requires n>0, ensures contexts(p,n).drop_last()==contexts(p,(n-1) as nat),
{assert(contexts(p,n).drop_last() =~= contexts(p,(n-1) as nat));}
pub open spec fn ranked(p:Population,n:nat,f:spec_fn(nat)->nat)->nat {
    let l=contexts(p,n);finite::sum(sampler::mass(l),|i:nat|f(sampler::draw(l,i).unwrap()))
}
proof fn append(start:nat,extra:nat,f:spec_fn(nat)->nat)
    ensures finite::sum(start+extra,f)==finite::sum(start,f)+finite::sum(extra,|i:nat|f(start+i)),
    decreases extra,
{if extra>0 {append(start,(extra-1) as nat,f);}}
proof fn blocks(n:nat,width:nat,f:spec_fn(nat)->nat)
    ensures finite::sum(n*width,f)==finite::sum(n,|i:nat|finite::sum(width,|k:nat|f(i*width+k))),
    decreases n,
{
    if n>0 {let i=(n-1) as nat;blocks(i,width,f);append(i*width,width,f);
        assert(n*width==i*width+width) by(nonlinear_arith) requires n==i+1;
    } else {assert(n*width==0) by(nonlinear_arith) requires n==0;}
}
proof fn tally(p:Population,n:nat,f:spec_fn(nat)->nat)
    ensures ranked(p,n,f)==finite::sum(n,|j:nat|(p.weight)(j)*f(j)),
    decreases n,
{
    if n>0 {
        let j=(n-1) as nat;let l=contexts(p,n);let old=contexts(p,j);
        context_prefix(p,n);tally(p,j,f);
        let start=sampler::mass(old);let extra=(p.weight)(j);
        assert(l.last()==(j,extra));
        let score=|k:nat|f(sampler::draw(l,k).unwrap());
        let prior=|k:nat|f(sampler::draw(old,k).unwrap());
        append(start,extra,score);
        assert forall|k:nat|k<start implies #[trigger] score(k)==prior(k) by {}
        r::ext(start,score,prior);
        let tail=|k:nat|score(start+k);
        assert forall|k:nat|k<extra implies #[trigger] tail(k)==f(j) by {}
        r::ext(extra,tail,|_:nat|f(j));roster::split_law::constant(extra,f(j));
    }
}
pub open spec fn select_ticket(p:Population,context_rank:nat,key:nat)->Option<nat> {
    match sampler::draw(contexts(p,p.contexts),context_rank) {
        Some(c) if key<r::width(p)=>Some(c*r::width(p)+key),_=>None,
    }
}
pub open spec fn scores(p:Population,f:spec_fn(nat)->nat)->nat {
    let width=r::width(p);
    finite::sum(sampler::mass(contexts(p,p.contexts)),|rank:nat|
        finite::sum(width,|key:nat|f(select_ticket(p,rank,key).unwrap())))
}
pub proof fn local(p:Population,f:spec_fn(nat)->nat)
    ensures scores(p,f)==r::sum(p,f),
{
    let width=r::width(p);let l=contexts(p,p.contexts);
    let by_context=|c:nat|finite::sum(width,|k:nat|f(c*width+k));
    let a=|rank:nat|finite::sum(width,|key:nat|f(select_ticket(p,rank,key).unwrap()));
    let b=|rank:nat|by_context(sampler::draw(l,rank).unwrap());
    assert forall|rank:nat|rank<sampler::mass(l) implies #[trigger] a(rank)==b(rank) by {
        sampler::extent(l,rank);let c=sampler::draw(l,rank).unwrap();
        r::ext(width,|key:nat|f(select_ticket(p,rank,key).unwrap()),|key:nat|f(c*width+key));
    }
    r::ext(sampler::mass(l),a,b);tally(p,p.contexts,by_context);
    let term=r::terms(p,f);blocks(p.contexts,width,term);
    let block=|c:nat|finite::sum(width,|k:nat|term(c*width+k));
    let weighted=|c:nat|(p.weight)(c)*by_context(c);
    assert forall|c:nat|c<p.contexts implies #[trigger] block(c)==weighted(c) by {
        let wt=(p.weight)(c);let vals=|k:nat|f(c*width+k);
        let left=|k:nat|term(c*width+k);let right=|k:nat|wt*vals(k);
        assert forall|k:nat|k<width implies #[trigger] left(k)==right(k) by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse((c*width+k) as int,width as int,c as int,k as int);
        }
        r::ext(width,left,right);roster::split_law::scale(width,wt,vals);
    }
    r::ext(p.contexts,block,weighted);
}
// A single bounded rank is equivalent to the two input coordinates at this worker.
pub open spec fn mass(p:Population)->nat {sampler::mass(contexts(p,p.contexts))*r::width(p)}
pub open spec fn ticket(p:Population,rank:nat)->Option<nat> {
    let width=r::width(p);
    if width==0 {None} else {select_ticket(p,rank/width,rank%width)}
}
pub proof fn single_rank(p:Population,f:spec_fn(nat)->nat)
    ensures finite::sum(mass(p),|rank:nat|f(ticket(p,rank).unwrap()))==scores(p,f),
{
    let n=sampler::mass(contexts(p,p.contexts));let width=r::width(p);
    let term=|k:nat|f(ticket(p,k).unwrap());blocks(n,width,term);
    let one=|c:nat|finite::sum(width,|k:nat|term(c*width+k));
    let two=|c:nat|finite::sum(width,|k:nat|f(select_ticket(p,c,k).unwrap()));
    assert forall|c:nat|c<n implies #[trigger] one(c)==two(c) by {
        let l=|k:nat|term(c*width+k);let r=|k:nat|f(select_ticket(p,c,k).unwrap());
        assert forall|k:nat|k<width implies #[trigger] l(k)==r(k) by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse((c*width+k) as int,width as int,c as int,k as int);
        }
        r::ext(width,l,r);
    }
    r::ext(n,one,two);
}
pub proof fn skipped(p:Population,score:nat)
    ensures scores(p,|_:nat|score)==support::worker_mass(p)*score,
{local(p,|_:nat|score);support::constant_row(p,score);}
pub open spec fn fold(p:Population,f:w::Values)->w::Values {
    |u:w::Rows|scores(p,|j:nat|f(u.push(j)))
}
pub open spec fn sampled(ws:w::Workers,f:w::Values)->nat decreases ws.len(){
    if ws.len()==0 {f(seq![])} else {sampled(ws.drop_last(),fold(ws.last().law,f))}
}
pub proof fn product_law(ws:w::Workers,f:w::Values)
    ensures sampled(ws,f)==w::integrate(ws,f), decreases ws.len(),
{
    if ws.len()>0 {
        let w=ws.last();let ranked=fold(w.law,f);let orig=w::fold(w,f);
        assert forall|u:w::Rows|#[trigger] ranked(u)==orig(u) by {local(w.law,|j:nat|f(u.push(j)));}
        assert(ranked =~= orig);product_law(ws.drop_last(),ranked);w::unfold(ws,f);
    }
}
pub proof fn test<X>(ws:w::Workers,map:spec_fn(w::Rows)->X,vote:spec_fn(X)->bool)
    ensures sampled(ws,|u:w::Rows|w::value(vote(map(u))))==
        g::shared_bit::passes(g::pushforward(pop::rows(ws),map),vote),
        sampled(ws,|_:w::Rows|1nat)==support::mass(ws),
{
    product_law(ws,|u:w::Rows|w::value(vote(map(u))));pop::image(ws,map,vote);
    product_law(ws,|_:w::Rows|1nat);support::constant(ws,1);
}
pub struct Pick<'a> { pub context:usize,pub coordinate:&'a [u8] }
pub fn pick<'a>(Ghost(p):Ghost<Population>,weights:&[Vec<u8>],rank:&[u8],limit:&[Vec<u8>],key:&'a [u8])->(out:Option<Pick<'a>>)
    requires weights.len()==p.contexts, forall|i:int|0<=i<p.contexts ==> {
        let b=#[trigger] weights@[i];b.len()==rank.len() && wide::value(b@)==(p.weight)(i as nat)},
        limit.len()==1,limit@[0].len()==key.len(),wide::value(limit@[0]@)==r::width(p),
    ensures match out {Some(v)=>v.context<p.contexts && v.coordinate@==key@ && (p.weight)(v.context as nat)>0
        && select_ticket(p,wide::value(rank@),wide::value(key@))==Some(v.context as nat*r::width(p)+wide::value(key@)),
        None=>select_ticket(p,wide::value(rank@),wide::value(key@)).is_none()},
{
    let ghost l=contexts(p,p.contexts);
    let c=match wide::select::<nat>(weights,rank,Ghost(l)){Some(c)=>c,None=>return None};
    let ghost bounds=seq![(0nat,r::width(p))];
    assert(bounds.drop_last().len()==0);
    proof {sampler::extent(bounds,wide::value(key@));}
    if wide::select::<nat>(limit,key,Ghost(bounds)).is_none(){return None;}
    Some(Pick{context:c,coordinate:key})
}

pub struct Input {
    pub weights:Vec<Vec<u8>>, pub rank:Vec<u8>, pub limit:Vec<Vec<u8>>, pub key:Vec<u8>,
}
pub open spec fn encoded(x:Input,p:Population)->bool {
    &&& x.weights.len()==p.contexts
    &&& forall|j:int|0<=j<p.contexts ==> {
        let bytes=#[trigger] x.weights@[j];bytes.len()==x.rank.len() && wide::value(bytes@)==(p.weight)(j as nat)}
    &&& x.limit.len()==1 && x.limit@[0].len()==x.key.len() && wide::value(x.limit@[0]@)==r::width(p)
}
pub open spec fn selected(x:Input,p:Population)->Option<nat> {
    select_ticket(p,wide::value(x.rank@),wide::value(x.key@))
}
pub fn roster(inputs:&[Input],Ghost(ws):Ghost<w::Workers>)->(out:Option<Vec<usize>>)
    requires inputs.len()==ws.len(),forall|i:int|0<=i<ws.len() ==> encoded(#[trigger] inputs@[i],ws[i].law),
    ensures match out {
        Some(cs)=>cs.len()==ws.len() && forall|i:int|0<=i<ws.len() ==> {
            let p=ws[i].law;let x=inputs@[i];let c=#[trigger] cs@[i];
            c<p.contexts && (p.weight)(c as nat)>0 &&
            selected(x,p)==Some(c as nat*r::width(p)+wide::value(x.key@))},
        None=>exists|i:int|0<=i<ws.len() && selected(#[trigger] inputs@[i],ws[i].law).is_none(),
    },
{
    let mut i=0usize;let mut cs=Vec::<usize>::new();
    while i<inputs.len()
        invariant inputs.len()==ws.len(),i==cs.len(),i<=ws.len(),
            forall|j:int|0<=j<ws.len() ==> encoded(#[trigger] inputs@[j],ws[j].law),
            forall|j:int|0<=j<i ==> {
                let p=ws[j].law;let x=inputs@[j];let c=#[trigger] cs@[j];
                c<p.contexts && (p.weight)(c as nat)>0 &&
                selected(x,p)==Some(c as nat*r::width(p)+wide::value(x.key@))},
        decreases inputs.len()-i,
    {
        let x=&inputs[i];let ghost p=ws[i as int].law;
        match pick(Ghost(p),&x.weights,&x.rank,&x.limit,&x.key) {
            Some(choice)=>cs.push(choice.context),
            None=>{assert(selected(inputs@[i as int],p).is_none());return None;},
        }
        i+=1;
    }
    Some(cs)
}
}
