pub mod issuer_sampler_bound {
use super::*;
use issuer_likelihood::{self as l,distribution,likelihood};
use public_issuer_sampler::{self as ps,Table};
use issuance_coupling::{self as ic,Log};
use issuance_refinement::{self as ir,VisibleEvent};
use multi_context::{self as mc,PublicAttempt};
use public_context::Issuer;
use confined_boundary::finite_oracle::{Law,power,weight};
use confined_boundary::receipt_public_law::{atom,support};
use issuer_overlap::{self as overlap,project};
use issuance_law as law;
verus! {

// Counts each covered complete word exactly once; zero-weight and duplicate
// input records are allowed. This function never constructs the simulator law.
pub open spec fn certificate(t:Table,known:Law<Log>,total:nat,n:nat,scan:Law<Log>)->nat
    decreases scan.len(),
{
    if scan.len()==0 {0} else {
        let p=scan.drop_last();let w=scan.last().0;let before=certificate(t,known,total,n,p);
        if support(p).contains(w) {before}
        else {
            let a=atom(known,w)*power(256,n);let b=likelihood(t,Seq::empty(),w,n)*total;
            before + if a<b {a}else{b}
        }
    }
}
proof fn agrees(t:Table,known:Law<Log>,total:nat,n:nat,scan:Law<Log>)
    ensures certificate(t,known,total,n,scan)==weight(overlap::certificate(
        known,distribution(t,Seq::empty(),n),total,scan)),decreases scan.len(),
{
    let empty=Seq::empty();let d=distribution(t,empty,n);
    l::population(n,|coins:Seq<u8>|ps::run(t,empty,coins));
    if scan.len()>0 {
        let p=scan.drop_last();let w=scan.last().0;
        agrees(t,known,total,n,p);l::probability(t,empty,w,n);
        let old=overlap::certificate(known,d,total,p);
        let v=overlap::shared(known,d,total,w);
        assert(old.push((w,v)).drop_last() =~= old);
    }
}
pub open spec fn source<I:Issuer>(rows:Law<Seq<PublicAttempt>>)->Law<Log> {
    project(rows,|xs:Seq<PublicAttempt>|ic::source::<I>(xs))
}
pub open spec fn legal<I:Issuer>(rows:Law<Seq<PublicAttempt>>)->bool {
    forall|i:int|0<=i<rows.len() ==> ir::legal_history::<I>((#[trigger] rows[i]).0)
}
pub open spec fn gap<I:Issuer>(t:Table,actual:Law<Seq<PublicAttempt>>,n:nat,test:spec_fn(Seq<VisibleEvent>)->bool)->int {
    (law::count(actual,|a:Seq<PublicAttempt>|test(ir::history::<I>(a)))*power(256,n)) as int
       -(law::count(distribution(t,Seq::empty(),n),|w:Log|test(ic::flatten(w)))*weight(actual)) as int
}
proof fn visible<I:Issuer>(t:Table,actual:Law<Seq<PublicAttempt>>,n:nat,test:spec_fn(Seq<VisibleEvent>)->bool)
    requires legal::<I>(actual),
    ensures gap::<I>(t,actual,n,test)==law::score(source::<I>(actual),distribution(t,Seq::empty(),n),
                |w:Log|test(ic::flatten(w))),
        weight(source::<I>(actual))==weight(actual),
{
    let parse=|xs:Seq<PublicAttempt>|ic::source::<I>(xs);let p=|w:Log|test(ic::flatten(w));
    let left=|xs:Seq<PublicAttempt>|test(ir::history::<I>(xs));
    assert forall|i:int|0<=i<actual.len() implies left((#[trigger] actual[i]).0)==p(parse(actual[i].0))
        by {ic::original::<I>(actual[i].0);}
    law::equal_scores(actual,left,|xs:Seq<PublicAttempt>|p(parse(xs)));law::mapped(actual,parse,p);
    l::population(n,|coins:Seq<u8>|ps::run(t,Seq::empty(),coins));
}
pub proof fn partial<I:Issuer>(t:Table,actual:Law<Seq<PublicAttempt>>,known:Law<Log>,n:nat,test:spec_fn(Seq<VisibleEvent>)->bool)
    requires legal::<I>(actual),overlap::covered(source::<I>(actual),known),
    ensures ({
        let saved=certificate(t,known,weight(actual),n,known);
        let denom=weight(actual)*power(256,n);let g=gap::<I>(t,actual,n,test);
        &&& saved<=denom && g+saved<=denom && -g+saved<=denom
    }),
{
    let a=source::<I>(actual);let b=distribution(t,Seq::empty(),n);let p=|w:Log|test(ic::flatten(w));
    visible::<I>(t,actual,n,test);agrees(t,known,weight(a),n,known);
    l::population(n,|coins:Seq<u8>|ps::run(t,Seq::empty(),coins));
    overlap::partial_coverage(a,b,known,p);
}
pub proof fn sharp<I:Issuer>(t:Table,actual:Law<Seq<PublicAttempt>>,n:nat,test:spec_fn(Seq<VisibleEvent>)->bool)
    requires legal::<I>(actual),
    ensures ({
        let a=source::<I>(actual);let d=weight(actual)*power(256,n);
        let keep=certificate(t,a,weight(actual),n,a);let loss=(d as int)-(keep as int);
        let optimal=|es:Seq<VisibleEvent>| {
            let w=ic::read(es);
            atom(a,w)*power(256,n)>likelihood(t,Seq::empty(),w,n)*weight(actual)
        };
        &&& -loss<=gap::<I>(t,actual,n,test)<=loss && gap::<I>(t,actual,n,optimal)==loss
    }),
{
    let a=source::<I>(actual);let b=distribution(t,Seq::empty(),n);
    let p=|w:Log|test(ic::flatten(w));
    let optimal=|es:Seq<VisibleEvent>| {
        let w=ic::read(es);
        atom(a,w)*power(256,n)>likelihood(t,Seq::empty(),w,n)*weight(actual)
    };
    visible::<I>(t,actual,n,test);visible::<I>(t,actual,n,optimal);
    l::population(n,|coins:Seq<u8>|ps::run(t,Seq::empty(),coins));
    law::both(a,b,p);law::covered_mass(a,b);agrees(t,a,weight(a),n,a);
    assert forall|w:Log|optimal(#[trigger] ic::flatten(w))==law::best(a,b)(w)
        by {ic::lossless(w);l::probability(t,Seq::empty(),w,n);}
    assert((|w:Log|optimal(ic::flatten(w))) =~= law::best(a,b));
}

// One table can serve both experiments. Cross-multiplication permits different
// source populations, and each source can have a different partial certificate.
pub proof fn common_kernel<A:Issuer,B:Issuer>(
    t:Table, left:Law<Seq<PublicAttempt>>, right:Law<Seq<PublicAttempt>>,
    left_known:Law<Log>, right_known:Law<Log>, n:nat, test:spec_fn(Seq<VisibleEvent>)->bool,
)
    requires legal::<A>(left),legal::<B>(right),
        overlap::covered(source::<A>(left),left_known),overlap::covered(source::<B>(right),right_known),
    ensures ({
        let a=weight(left) as int;let b=weight(right) as int;let tickets=power(256,n) as int;
        let ca=certificate(t,left_known,weight(left),n,left_known) as int;
        let cb=certificate(t,right_known,weight(right),n,right_known) as int;
        let lax=(a*tickets-ca)*b+(b*tickets-cb)*a;
        let pa=law::count(left,|xs:Seq<PublicAttempt>|test(ir::history::<A>(xs))) as int;
        let pb=law::count(right,|xs:Seq<PublicAttempt>|test(ir::history::<B>(xs))) as int;
        let difference=(pa*b-pb*a)*tickets;
        &&& -lax<=difference<=lax
    }),
{
    partial::<A>(t,left,left_known,n,test);partial::<B>(t,right,right_known,n,test);
    let a=weight(left) as int;let b=weight(right) as int;let tickets=power(256,n) as int;
    let ca=certificate(t,left_known,weight(left),n,left_known) as int;
    let cb=certificate(t,right_known,weight(right),n,right_known) as int;
    let ga=gap::<A>(t,left,n,test);let gb=gap::<B>(t,right,n,test);
    let ea=a*tickets-ca;let eb=b*tickets-cb;
    assert(-(ea*b)<=ga*b<=ea*b) by(nonlinear_arith) requires -ea<=ga<=ea,b>=0;
    assert(-(eb*a)<=gb*a<=eb*a) by(nonlinear_arith) requires -eb<=gb<=eb,a>=0;
    let pa=law::count(left,|xs:Seq<PublicAttempt>|test(ir::history::<A>(xs))) as int;
    let pb=law::count(right,|xs:Seq<PublicAttempt>|test(ir::history::<B>(xs))) as int;
    let sim=law::count(distribution(t,Seq::empty(),n),|w:Log|test(ic::flatten(w))) as int;
    assert((pa*b-pb*a)*tickets==ga*b-gb*a) by(nonlinear_arith)
        requires ga==pa*tickets-sim*a,gb==pb*tickets-sim*b;
    assert(-(ea*b+eb*a)<=ga*b-gb*a<=ea*b+eb*a);
}

// Compatibility with the actual typed setup query, including absent calls.
// Every step uses the original simulator's reached directive and its own coin.
pub open spec fn queried<I:Issuer,U>(t:Table,x:ic::Trial<Log,U,u8>,n:nat)->Log
    decreases n,
{
    if n==0 {x.initial} else {
        let i=n as int-1;let h=queried::<I,U>(t,x,i as nat);
        let p=ir::inputs(mc::mode(i),x.public[i]);
        match ir::directive::<I>()((),p,()) {None=>h,Some(c)=>h.push((c,ps::pick(t.bands(h,c),x.coins[i] as nat)))}
    }
}
pub proof fn original_simulator<I:Issuer,U>(t:Table,x:ic::Trial<Log,U,u8>,n:nat)
    requires n<=x.public.len(),n<=x.coins.len(),n<=x.private.len(),x.initial.len()==0,
    ensures ({
        let h=queried::<I,U>(t,x,n);let o=ic::simulated::<I,Log,U,u8>(x,ps::provider::<U>(t),n);
        let r=ir::replay::<I,Log,U,u8>(x.initial,ps::provider::<U>(t),x.public,x.private,x.coins,n);
        &&& o==(h,h) && r==(h,ic::flatten(h))
    }),decreases n,
{
    ic::ideal_path::<I,Log,U,u8>(x,ps::provider::<U>(t),n);
    if n>0 {original_simulator::<I,U>(t,x,(n-1) as nat);}
    else {assert(x.initial =~= Seq::empty());}
}
proof fn append_ticket(t:Table,h:Log,coins:Seq<u8>,j:u8)
    ensures ps::run(t,h,coins.push(j))==l::transition(t,ps::run(t,h,coins),j),decreases coins.len(),
{
    assert(coins.push(j) =~= coins+seq![j]);
    ps::concatenate(t,h,coins,seq![j]);
    let before=ps::run(t,h,coins);
    assert(seq![j].skip(1) =~= Seq::<u8>::empty());
    assert(ps::run(t,before,seq![j])==l::transition(t,before,j)) by {
        match t.policy(before) {
            Some(c)=>{let r=ps::pick(t.bands(before,c),j as nat);
                assert(ps::run(t,before.push((c,r)),Seq::empty())==before.push((c,r)));},
            None=>{},
        }
    }
}
pub open spec fn follows<I:Issuer,U>(t:Table,x:ic::Trial<Log,U,u8>,i:int)->bool {
    ir::directive::<I>()((), ir::inputs(mc::mode(i),x.public[i]),())==
        t.policy(ps::run(t,x.initial,x.coins.take(i)))
}
pub proof fn scheduled<I:Issuer,U>(t:Table,x:ic::Trial<Log,U,u8>,n:nat)
    requires n<=x.public.len(),n<=x.coins.len(),n<=x.private.len(),x.initial.len()==0,
        forall|i:int|0<=i<n ==> #[trigger] follows::<I,U>(t,x,i),
    ensures ir::replay::<I,Log,U,u8>(x.initial,ps::provider::<U>(t),x.public,x.private,x.coins,n).1==
            ic::flatten(ps::run(t,x.initial,x.coins.take(n as int))),
    decreases n,
{
    original_simulator::<I,U>(t,x,n);
    if n>0 {
        let i=n as int-1;let coins=x.coins.take(i);
        scheduled::<I,U>(t,x,i as nat);original_simulator::<I,U>(t,x,i as nat);
        let before=queried::<I,U>(t,x,i as nat);let own=ps::run(t,x.initial,coins);
        ic::lossless(before);ic::lossless(own);assert(before==own);
        assert(x.coins.take(n as int) =~= coins.push(x.coins[i]));
        append_ticket(t,x.initial,coins,x.coins[i]);assert(follows::<I,U>(t,x,i));
    }
}

} // verus!
}
