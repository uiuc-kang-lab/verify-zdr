pub mod online_entropy {
use super::*;
use online_prefix::{Rows,walk};
use online_law::{count,split,equal,constant,score,stopped_law,layout};
use application_prefix::{Word,TestCut,branching::enough};
use stopped_public_observer::{cut,Rule};
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod,lemma_mod_multiples_vanish,lemma_small_mod};
verus! {
pub open spec fn rank(n:nat,w:nat,x:nat)->Option<nat> {
    if w==0 || x>=n/w*w {None} else {Some(x%w)}
}
/// The public entry starts the actual Watch only after acceptance of the initial word.
pub fn sample_and_run<K,R:stopped_public_observer::PublicRule<K,u32>>(
    table:&[Vec<online_prefix::Band>],bound:u32,total:u32,sample:u32,bits:&[bool],seed:K,rule:R)
    ->(result:Option<(stopped_public_observer::Watch<K,u32,R>,online_prefix::Counts)>)
    requires bits.len()<=u32::MAX,forall|i:int|0<=i<table.len() ==> (#[trigger]table@[i]).len()<=bound,
    ensures ({let chosen=rank(0x100000000nat,total as nat,sample as nat);
        match chosen {None=>result.is_none(),Some(j)=>{
            let r=|s:K,h:Word<u32>|rule.test(s,h);
            let p=walk(online_prefix::rows(table@),0,total as nat,j,bits@,seed,r,cut(seed,r,Seq::empty()));
            result.is_some() && ({let (watch,cost)=result.unwrap();
                watch.view()==p.cut && cost.end==p.end && cost.probes==p.probes && cost.queries==p.queries
                && cost.queries<=bits.len() && cost.probes<=cost.queries*(bound as nat)})}}}),
{
    let j=match online_prefix::initial(sample,total){None=>return None,Some(j)=>j};
    let mut watch=stopped_public_observer::Watch::new(seed,rule);
    let info=online_prefix::run(table,bound,0,total,j,bits,&mut watch);
    Some((watch,info))
}
pub proof fn complete_blocks(w:nat,k:nat,f:spec_fn(nat)->nat)
    requires w>0,
    ensures count(k*w,|x:nat|f(x%w))==k*count(w,f),decreases k,
{
    if k>0 {
        let a=(k-1) as nat;let start=a*w;let g=|x:nat|f(x%w);
        complete_blocks(w,a,f);split(start,w,g);
        let shift=|j:nat|g(start+j);
        assert forall|j:nat|j<w implies #[trigger]shift(j)==f(j) by{
            assert(start==w*a) by(nonlinear_arith) requires start==a*w;
            lemma_mod_multiples_vanish(a as int,j as int,w as int);lemma_small_mod(j,w);
        }
        equal(w,shift,f);assert(k*w==start+w) by(nonlinear_arith) requires k==a+1,start==a*w;
        let z=count(w,f);assert(k*z==a*z+z) by(nonlinear_arith) requires k==a+1;
    }else {assert(k*w==0 && k*count(w,f)==0) by(nonlinear_arith) requires k==0;}
}
pub proof fn finite_source(n:nat,w:nat,f:spec_fn(nat)->nat,missing:nat)
    requires w>0,
    ensures count(n,|x:nat| match rank(n,w,x){Some(j)=>f(j),None=>missing})
       == (n/w)*count(w,f)+(n%w)*missing,
{
    let q=n/w;let base=q*w;let extra=n%w;
    lemma_fundamental_div_mod(n as int,w as int);
    assert(base==w*q) by(nonlinear_arith) requires base==q*w;assert(n==base+extra);
    let observed=|x:nat|match rank(n,w,x){Some(j)=>f(j),None=>missing};
    split(base,extra,observed);complete_blocks(w,q,f);
    equal(base,observed,|x:nat|f(x%w));constant(extra,|j:nat|observed(base+j),missing);
}
pub proof fn fixed_word<K>(t:Rows,l:Law<Word<u32>>,s:K,r:Rule<K,u32>,bits:Seq<bool>,f:TestCut<u32>,on_reject:bool)
    requires weight(l)>0,layout(t,l,0,weight(l),Seq::empty(),s,r,bits.len()),enough(l,Seq::empty(),bits.len()),
    ensures ({let n=0x100000000nat;let w=weight(l);let yes=stopped_public_law::yes(l,|x:Word<u32>|f(cut(s,r,x)));
        let m=if on_reject{1nat}else{0nat};
        let vote=|j:nat|score(walk(t,0,w,j,bits,s,r,cut(s,r,Seq::empty())),f);
        count(n,|x:nat|match rank(n,w,x){Some(j)=>vote(j),None=>m})==(n/w)*yes+(n%w)*m}),
{
    let w=weight(l);let h=Seq::empty();
    let vote=|j:nat|score(walk(t,0,w,j,bits,s,r,cut(s,r,h)),f);
    stopped_law(t,l,s,r,bits,f);
    finite_source(0x100000000nat,w,vote,if on_reject{1}else{0});
}
pub proof fn independent<K>(t:Rows,l:Law<Word<u32>>,s:K,r:Rule<K,u32>,tapes:Law<Seq<bool>>,f:TestCut<u32>)
    requires forall|i:int|0<=i<tapes.len() && (#[trigger]tapes[i]).1>0 ==>
        layout(t,l,0,weight(l),Seq::empty(),s,r,tapes[i].0.len()) && enough(l,Seq::empty(),tapes[i].0.len()),
    ensures expectation(tapes,|bits:Seq<bool>|count(weight(l),|j:nat|
            score(walk(t,0,weight(l),j,bits,s,r,cut(s,r,Seq::empty())),f)))
        ==weight(tapes)*stopped_public_law::yes(l,|x:Word<u32>|f(cut(s,r,x))),decreases tapes.len(),
{
    let yes=stopped_public_law::yes(l,|x:Word<u32>|f(cut(s,r,x)));
    if tapes.len()>0 {
        let prev=tapes.drop_last();let (bits,k)=tapes.last();assert(tapes[tapes.len()-1]==(bits,k));
        assert forall|i:int|0<=i<prev.len() && (#[trigger]prev[i]).1>0 implies
            layout(t,l,0,weight(l),Seq::empty(),s,r,prev[i].0.len()) && enough(l,Seq::empty(),prev[i].0.len()) by {assert(prev[i]==tapes[i]);}
        independent(t,l,s,r,prev,f);
        if k>0 {stopped_law(t,l,s,r,bits,f);}
        let vote=|b:Seq<bool>|count(weight(l),|j:nat|score(walk(t,0,weight(l),j,b,s,r,cut(s,r,Seq::empty())),f));
        assert(k*vote(bits)==k*yes) by(nonlinear_arith) requires k==0 || vote(bits)==yes;
        assert(weight(tapes)*yes==weight(prev)*yes+k*yes) by(nonlinear_arith)
            requires weight(tapes)==weight(prev)+k;
    }else {assert(weight(tapes)*yes==0) by(nonlinear_arith) requires weight(tapes)==0;}
}
}
}
