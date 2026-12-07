//! Count complete independent entropy tapes, including unused draws after a decision.
use vstd::prelude::*;
use crate::{factor, joint, population, rank, sampler, wide};
use roster::{finite, probability::Population, product::rows, split_law, workers as w};
use confined_boundary::challenge_sampling as digits;

verus! {
pub struct Draw { pub bytes: nat, pub attempts: nat }
pub open spec fn space(d: Draw) -> nat { digits::power(256,d.bytes) }
pub open spec fn power(n:nat, k:nat)->nat decreases k {
    if k==0 {1} else {n*power(n,(k-1) as nat)}
}
pub open spec fn copies(s:nat,b:nat,k:nat)->nat decreases k {
    if k==0 {0} else {power(s,(k-1) as nat)+(s-b) as nat*copies(s,b,(k-1) as nat)}
}
// The first accepted word of the ordered tape. Every unconsumed suffix stays in its sample space.
pub open spec fn first(b:nat, tape:Seq<nat>)->Option<nat> decreases tape.len() {
    if tape.len()==0 {None} else if tape[0]<b {Some(tape[0])} else {first(b,tape.skip(1))}
}
pub open spec fn prepend(f:spec_fn(Seq<nat>)->nat,j:nat)->spec_fn(Seq<nat>)->nat { |xs:Seq<nat>|f(seq![j]+xs) }
pub open spec fn branches(s:nat,k:nat,n:nat,f:spec_fn(Seq<nat>)->nat)->nat decreases k,n {
    if k==0 {f(seq![])} else if n==0 {0} else {
        let j=(n-1) as nat;
        branches(s,k,j,f)+branches(s,(k-1) as nat,s,prepend(f,j))
    }
}
pub open spec fn enumerate(s:nat,k:nat,f:spec_fn(Seq<nat>)->nat)->nat {branches(s,k,s,f)}
proof fn peel_prefix(s:nat,k:nat,n:nat,f:spec_fn(Seq<nat>)->nat) requires k>0,
    ensures branches(s,k,n,f)==finite::sum(n,|j:nat|enumerate(s,(k-1) as nat,prepend(f,j))),
    decreases n,
{if n>0 {peel_prefix(s,k,(n-1) as nat,f);}}
pub proof fn byte_word(d:Draw,j:nat) requires j<space(d),
    ensures rank::encoding(j,d.bytes).len()==d.bytes,wide::value(rank::encoding(j,d.bytes))==j,
{rank::permute(j,d.bytes);}
pub proof fn reverse_word(bytes:Seq<u8>)
    ensures wide::value(bytes)<digits::power(256,bytes.len()),rank::encoding(wide::value(bytes),bytes.len())==bytes,
{rank::invert(bytes);}
pub open spec fn value(o:Option<nat>,f:spec_fn(nat)->nat,miss:nat)->nat {
    match o {Some(x)=>f(x),None=>miss}
}
pub open spec fn ballot(b:nat,f:spec_fn(nat)->nat,miss:nat)->spec_fn(Seq<nat>)->nat {
    |xs:Seq<nat>|value(first(b,xs),f,miss)
}
pub open spec fn count(s:nat,b:nat,k:nat,f:spec_fn(nat)->nat,miss:nat)->nat {
    enumerate(s,k,ballot(b,f,miss))
}
proof fn uniform(s:nat,k:nat,c:nat)
    ensures enumerate(s,k,|_:Seq<nat>|c)==power(s,k)*c, decreases k,
{
    if k>0 {
        let n=(k-1) as nat; uniform(s,n,c);
        let f=|_:Seq<nat>|c;
        peel_prefix(s,k,s,f);let term=|j:nat|enumerate(s,(k-1) as nat,prepend(f,j));
        assert forall|j:nat|j<s implies #[trigger] term(j)==enumerate(s,n,f) by {
            assert(prepend(f,j) =~= f);
        }
        rows::ext(s,term,|_:nat|enumerate(s,n,f));
        assert(enumerate(s,k,f)==finite::sum(s,term));
        split_law::constant(s,enumerate(s,n,|_:Seq<nat>|c));
        assert(enumerate(s,k,f)==s*enumerate(s,n,f));
        assert(s*(power(s,n)*c)==(s*power(s,n))*c) by(nonlinear_arith);
        assert(power(s,k)==s*power(s,n));
    } else {assert(power(s,k)==1);assert(enumerate(s,k,|_:Seq<nat>|c)==c);}
}
proof fn partition(s:nat,b:nat,f:spec_fn(nat)->nat,miss:nat)
    requires b<=s,
    ensures finite::sum(s,|j:nat|if j<b {f(j)} else {miss})==finite::sum(b,f)+(s-b) as nat*miss,
    decreases s,
{
    let g=|j:nat|if j<b{f(j)}else{miss};
    if s==b { rows::ext(b,g,f); assert((s-b) as nat*miss==0) by(nonlinear_arith) requires s==b; }
    else {let n=(s-1) as nat; partition(n,b,f,miss); assert(finite::sum(s,g)==finite::sum(n,g)+miss);
        assert((s-b) as nat*miss==(n-b) as nat*miss+miss) by(nonlinear_arith)
            requires s==n+1, n>=b;}
}
// On raw draws in [0,s), every valid rank has the same multiplicity; exhausted sequences
// have their full multiplicity, even for b=0 or a zero retry budget.
pub proof fn retry_law(s:nat,b:nat,k:nat,f:spec_fn(nat)->nat,miss:nat)
    requires b<=s,
    ensures count(s,b,k,f,miss)==copies(s,b,k)*finite::sum(b,f)+power((s-b) as nat,k)*miss,
    decreases k,
{
    if k>0 {
        let n=(k-1) as nat;let vote=ballot(b,f,miss);
        retry_law(s,b,n,f,miss);
        peel_prefix(s,k,s,vote);let term=|j:nat|enumerate(s,(k-1) as nat,prepend(vote,j));
        let good=|j:nat|power(s,n)*f(j);
        let earlier=count(s,b,n,f,miss);
        let cases=|j:nat|if j<b {good(j)} else {earlier};
        assert forall|j:nat|j<s implies #[trigger] term(j)==cases(j) by {
            let score=prepend(vote,j);
            assert forall|xs:Seq<nat>|#[trigger] score(xs)==if j<b{f(j)}else{vote(xs)} by {
                let a=seq![j]+xs;assert(a[0]==j);assert(a.skip(1) =~= xs);
            }
            if j<b {assert(score =~= (|_:Seq<nat>|f(j)));uniform(s,n,f(j));}
            else {assert(score =~= vote);}
        }
        rows::ext(s,term,cases);partition(s,b,good,earlier);split_law::scale(b,power(s,n),f);
        let r=(s-b) as nat;let sum=finite::sum(b,f);
        assert(count(s,b,k,f,miss)==finite::sum(s,term));
        assert(count(s,b,k,f,miss)==power(s,n)*sum+r*earlier);
        assert(copies(s,b,k)==power(s,n)+r*copies(s,b,n));
        assert(power(r,k)==r*power(r,n));
        assert(power(s,n)*sum+r*earlier==(power(s,n)+r*copies(s,b,n))*sum+(r*power(r,n))*miss)
            by(nonlinear_arith) requires earlier==copies(s,b,n)*sum+power(r,n)*miss;
    } else {assert(count(s,b,k,f,miss)==miss);assert(copies(s,b,k)==0);assert(power((s-b) as nat,k)==1);}
}
proof fn singleton(n:nat,i:nat) ensures
    finite::sum(n,|j:nat|if j==i{1nat}else{0nat})==if i<n{1nat}else{0nat}, decreases n,
{if n>0 {singleton((n-1) as nat,i);}}
pub proof fn fibers(d:Draw,b:nat,j:nat)
    requires b<=space(d),
    ensures count(space(d),b,d.attempts,|x:nat|if x==j{1nat}else{0nat},0)==if j<b{copies(space(d),b,d.attempts)}else{0nat},
        count(space(d),b,d.attempts,|_:nat|0nat,1)==power((space(d)-b) as nat,d.attempts),
        power(space(d),d.attempts)==b*copies(space(d),b,d.attempts)+power((space(d)-b) as nat,d.attempts),
{
    let s=space(d);let k=d.attempts;
    singleton(b,j);retry_law(s,b,k,|x:nat|if x==j{1nat}else{0nat},0);
    split_law::constant(b,0);retry_law(s,b,k,|_:nat|0nat,1);
    split_law::constant(b,1);retry_law(s,b,k,|_:nat|1nat,1);
    let one=|_:nat|1nat;
    assert(ballot(b,one,1) =~= (|_:Seq<nat>|1nat)) by {
        assert forall|xs:Seq<nat>|#[trigger] ballot(b,one,1)(xs)==1 by {match first(b,xs){Some(_)=>{},None=>{}}}
    }
    uniform(s,k,1);
    assert(copies(s,b,k)*b==b*copies(s,b,k)) by(nonlinear_arith);
    if j<b {assert(finite::sum(b,|x:nat|if x==j{1nat}else{0nat})==1);}
    else {assert(finite::sum(b,|x:nat|if x==j{1nat}else{0nat})==0);}
}
pub struct Plan { pub context:Draw, pub key:Draw }
pub type Plans=spec_fn(nat)->Plan;
pub open spec fn bound(p:Population)->nat {sampler::mass(factor::contexts(p,p.contexts))}
pub open spec fn ok(p:Population,q:Plan)->bool {bound(p)<=space(q.context) && rows::width(p)<=space(q.key)}
pub open spec fn coefficient(p:Population,q:Plan)->nat {
    copies(space(q.context),bound(p),q.context.attempts)*copies(space(q.key),rows::width(p),q.key.attempts)
}
pub open spec fn attempted(p:Population,q:Plan,f:spec_fn(nat)->nat)->nat {
    count(space(q.context),bound(p),q.context.attempts,|c:nat|
        count(space(q.key),rows::width(p),q.key.attempts,|k:nat|f(factor::select_ticket(p,c,k).unwrap()),0),0)
}
pub proof fn worker(p:Population,q:Plan,f:spec_fn(nat)->nat,g:spec_fn(nat)->nat,h:nat)
    requires ok(p,q), forall|j:nat|#[trigger] f(j)==h*g(j),
    ensures attempted(p,q,f)==(coefficient(p,q)*h)*factor::scores(p,g),
{
    let b=bound(p);let w=rows::width(p);let x=q.context;let y=q.key;
    let nx=copies(space(x),b,x.attempts);let ny=copies(space(y),w,y.attempts);
    let raw=|c:nat|count(space(y),w,y.attempts,|k:nat|f(factor::select_ticket(p,c,k).unwrap()),0);
    let score=|c:nat|finite::sum(w,|k:nat|g(factor::select_ticket(p,c,k).unwrap()));
    let scaled=|c:nat|(ny*h)*score(c);
    assert forall|c:nat|c<b implies #[trigger] raw(c)==scaled(c) by {
        let a=|k:nat|f(factor::select_ticket(p,c,k).unwrap());let v=|k:nat|g(factor::select_ticket(p,c,k).unwrap());
        retry_law(space(y),w,y.attempts,a,0);
        assert(a =~= (|k:nat|h*v(k)));split_law::scale(w,h,v);
        assert(ny*(h*score(c))==(ny*h)*score(c)) by(nonlinear_arith);
    }
    retry_law(space(x),b,x.attempts,raw,0);
    rows::ext(b,raw,scaled);split_law::scale(b,ny*h,score);
    assert(nx*((ny*h)*finite::sum(b,score))==((nx*ny)*h)*finite::sum(b,score)) by(nonlinear_arith);
}
pub open spec fn admissible(ws:w::Workers,plan:Plans)->bool {
    forall|i:int|0<=i<ws.len() ==> ok(ws[i].law,#[trigger] plan(i as nat))
}
pub open spec fn step(p:Population,q:Plan,f:w::Values)->w::Values {
    |u:w::Rows|attempted(p,q,|j:nat|f(u.push(j)))
}
pub open spec fn product(ws:w::Workers,plan:Plans,f:w::Values)->nat decreases ws.len() {
    if ws.len()==0 {f(seq![])} else {
        let i=(ws.len()-1) as nat; let p=ws.last().law;
        product(ws.drop_last(),plan,step(p,plan(i),f))
    }
}
pub open spec fn scale(ws:w::Workers,plan:Plans)->nat decreases ws.len(){
    if ws.len()==0 {1} else {
        let i=(ws.len()-1) as nat;scale(ws.drop_last(),plan)*coefficient(ws.last().law,plan(i))
    }
}
proof fn weighted(ws:w::Workers,plan:Plans,f:w::Values,g:w::Values,h:nat)
    requires admissible(ws,plan),forall|u:w::Rows|#[trigger] f(u)==h*g(u),
    ensures product(ws,plan,f)==(scale(ws,plan)*h)*factor::sampled(ws,g), decreases ws.len(),
{
    if ws.len()>0 {
        let prev=ws.drop_last();let p=ws.last().law;let i=(ws.len()-1) as nat;let q=plan(i);let coeff=coefficient(p,q);
        assert(ws[i as int]==ws.last());assert(ok(p,q));
        assert forall|j:int|0<=j<prev.len() implies ok(prev[j].law,#[trigger] plan(j as nat)) by {assert(prev[j]==ws[j]);}
        let a=step(p,q,f);
        let b=factor::fold(p,g);
        assert forall|u:w::Rows|#[trigger] a(u)==(coeff*h)*b(u) by {
            worker(p,q,|j:nat|f(u.push(j)),|j:nat|g(u.push(j)),h);
        }
        weighted(prev,plan,a,b,coeff*h);
        assert(product(ws,plan,f)==product(prev,plan,a));
        assert(factor::sampled(ws,g)==factor::sampled(prev,b));
        assert(scale(ws,plan)==scale(prev,plan)*coeff);
        assert((scale(prev,plan)*(coeff*h))*factor::sampled(prev,b)==((scale(prev,plan)*coeff)*h)*factor::sampled(prev,b)) by(nonlinear_arith);
        assert(product(ws,plan,f)==(scale(ws,plan)*h)*factor::sampled(ws,g));
    } else {
        let empty=Seq::<nat>::empty();
        assert(product(ws,plan,f)==f(empty));assert(factor::sampled(ws,g)==g(empty));assert(scale(ws,plan)==1);
        assert(f(empty)==h*g(empty));
    }
}
pub proof fn roster<X>(ws:w::Workers,plan:Plans,map:spec_fn(w::Rows)->X,vote:spec_fn(X)->bool)
    requires admissible(ws,plan),
    ensures product(ws,plan,|u:w::Rows|w::value(vote(map(u))))==
        scale(ws,plan)*joint::shared_bit::passes(joint::pushforward(population::rows(ws),map),vote),
        product(ws,plan,|_:w::Rows|1nat)==scale(ws,plan)*roster::support::mass(ws),
{
    let f=|u:w::Rows|w::value(vote(map(u)));weighted(ws,plan,f,f,1);
    weighted(ws,plan,|_:w::Rows|1nat,|_:w::Rows|1nat,1);factor::test(ws,map,vote);
}

pub open spec fn total(d:Draw)->nat {power(space(d),d.attempts)}
pub open spec fn fails(d:Draw,b:nat)->nat {count(space(d),b,d.attempts,|_:nat|0nat,1)}
pub open spec fn succeeds(d:Draw,b:nat)->nat {b*copies(space(d),b,d.attempts)}
pub open spec fn worker_fail(p:Population,q:Plan)->nat {
    // A failed context leaves the reserved coordinate tape entirely unconstrained.
    fails(q.context,bound(p))*total(q.key)+succeeds(q.context,bound(p))*fails(q.key,rows::width(p))
}
pub open spec fn volume(q:Plan)->nat {total(q.context)*total(q.key)}
pub open spec fn all(ws:w::Workers,plan:Plans)->nat decreases ws.len(){
    if ws.len()==0 {1} else {all(ws.drop_last(),plan)*volume(plan((ws.len()-1) as nat))}
}
pub open spec fn failed(ws:w::Workers,plan:Plans)->nat decreases ws.len(){
    if ws.len()==0 {0} else {
        let prev=ws.drop_last();let q=plan((ws.len()-1) as nat);
        failed(prev,plan)*volume(q)+product(prev,plan,|_:w::Rows|1nat)*worker_fail(ws.last().law,q)
    }
}
proof fn context_mass(p:Population,n:nat)
    ensures sampler::mass(factor::contexts(p,n))==finite::sum(n,p.weight),decreases n,
{
    if n>0 {
        let j=(n-1) as nat;let law=factor::contexts(p,n);context_mass(p,j);
        assert(law.drop_last() =~= factor::contexts(p,j));assert(law.last()==(j,(p.weight)(j)));
    }
}
proof fn unit_mass(p:Population)
    ensures roster::support::worker_mass(p)==bound(p)*rows::width(p),
{
    context_mass(p,p.contexts);
    assert(rows::width(p)*bound(p)==bound(p)*rows::width(p)) by(nonlinear_arith);
}
proof fn exhaust_pair(p:Population,q:Plan)
    requires ok(p,q),
    ensures coefficient(p,q)*roster::support::worker_mass(p)+worker_fail(p,q)==volume(q),
{
    let x=q.context;let y=q.key;let b=bound(p);let w=rows::width(p);
    fibers(x,b,0);fibers(y,w,0);unit_mass(p);
    let a=copies(space(x),b,x.attempts);let c=copies(space(y),w,y.attempts);
    let vx=total(x);let vy=total(y);let fx=fails(x,b);let fy=fails(y,w);
    assert((a*c)*(b*w)+fx*vy+(b*a)*fy==vx*vy) by(nonlinear_arith)
        requires vx==b*a+fx, vy==w*c+fy;
}
pub proof fn denominator(ws:w::Workers,plan:Plans)
    requires admissible(ws,plan),
    ensures
        all(ws,plan)==product(ws,plan,|_:w::Rows|1nat)+failed(ws,plan),
        failed(ws,plan)==(all(ws,plan)-scale(ws,plan)*roster::support::mass(ws)) as nat,
    decreases ws.len(),
{
    let one=|_:w::Rows|1nat;
    weighted(ws,plan,one,one,1);factor::test(ws,|u:w::Rows|u,|_:w::Rows|true);
    if ws.len()>0 {
        let prev=ws.drop_last();let p=ws.last().law;let i=(ws.len()-1) as nat;let q=plan(i);
        assert(ws[i as int]==ws.last());assert(ok(p,q));exhaust_pair(p,q);
        assert forall|j:int|0<=j<prev.len() implies ok(prev[j].law,#[trigger] plan(j as nat)) by {assert(prev[j]==ws[j]);}
        denominator(prev,plan);weighted(prev,plan,one,one,1);factor::test(prev,|u:w::Rows|u,|_:w::Rows|true);
        let a=scale(prev,plan);let b=roster::support::mass(prev);
        let c=coefficient(p,q);let d=roster::support::worker_mass(p);let loss=failed(prev,plan);
        let f=worker_fail(p,q);let v=volume(q);let base=all(prev,plan);
        assert((a*c)*(b*d)+loss*v+(a*b)*f==base*v) by(nonlinear_arith)
            requires base==a*b+loss, c*d+f==v;
    }
}

}
