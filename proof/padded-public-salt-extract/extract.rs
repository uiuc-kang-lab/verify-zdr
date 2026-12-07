//! Separate the honest direct DH challenge from extraction at the selected public Noise salt.
use vstd::prelude::*;
use vstd::arithmetic::mul::{
    lemma_mul_inequality, lemma_mul_inequality_converse, lemma_mul_is_associative,
    lemma_mul_is_commutative, lemma_mul_is_distributive_add,
};
use roster::{continuation as c,direct,experiment as e,finite as f,first,noise,odh_traffic as o,
    probability::Population,product,reduction as k,split_law as s,stopped as st,two};
verus! {
pub struct Reference {pub size:nat,pub point:spec_fn(nat)->e::Point}
// A single challenger supplies both public keys and either the related or independent point.
// The tester never receives the two secret exponents.
pub open spec fn test(p:Population,v:first::Vote,i:nat,names:first::Powers,prk:k::Bytes)->nat{
    if v(i,names,k::expand(k::keyed(p.h,prk))){(p.weight)(i)}else{0}
}
pub open spec fn extract(p:Population,point:k::Bytes)->k::Bytes{(p.h)(first::initial()@,point)}
pub enum Branch {Related,Independent,Uniform}
pub open spec fn leaf(p:Population,v:first::Vote,r:Reference,b:Branch,i:nat,u:nat,t:nat,j:nat)->nat{
    let q=p.setup(u);let names=q.public().names;
    let key=match b{
        Branch::Related=>extract(p,(p.group.encode)(p.group.shared(q.keys))),
        Branch::Independent=>extract(p,(p.group.encode)((r.point)(j))),
        Branch::Uniform=>k::salt(k::deck(1,t),0),
    };
    test(p,v,i,names,key)
}
pub proof fn native<N:noise::Primitives>(base:Population,v:first::Vote,r:Reference,i:nat,u:nat,t:nat,j:nat)
    requires base.h==(|key:k::Bytes,msg:k::Bytes|noise::hmac_model::<N>(key,msg)),
    ensures ({let p=first::experiment(base,v);let q=p.setup(u);let dh=(p.group.encode)(p.group.shared(q.keys));
        let suite=first::initial()@;
        leaf(p,v,r,Branch::Related,i,u,t,j)==if v(i,q.public().names,
            (noise::hkdf_first::<N>(suite,dh),noise::hkdf_second::<N>(suite,dh))){(p.weight)(i)}else{0nat}
    }),
{
    let p=first::experiment(base,v);first::noise::<N>(p,u);
}
// The random comparison key really is the second of four independently enumerated 32-byte words.
pub proof fn uniform(base:Population,v:first::Vote,r:Reference,i:nat,u:nat,j:nat,a:nat,b:nat,c:nat,d:nat)
    requires a<s::width(),b<s::width(),c<s::width(),d<s::width(),
    ensures ({let p=first::experiment(base,v);let names=p.setup(u).public().names;
        leaf(p,v,r,Branch::Uniform,i,u,s::tag(a,b,c,d),j)==test(p,v,i,names,s::word(b))}),
{s::decode(a,b,c,d);}
pub open spec fn cell(p:Population,v:first::Vote,r:Reference,b:Branch,i:nat,u:nat,t:nat)->nat{
    f::sum(r.size,|j:nat|leaf(p,v,r,b,i,u,t,j))
}
pub open spec fn layer(p:Population,v:first::Vote,r:Reference,b:Branch,i:nat,u:nat)->nat{
    f::sum(k::space(1),|t:nat|cell(p,v,r,b,i,u,t))
}
pub open spec fn top(p:Population,v:first::Vote,r:Reference,b:Branch,i:nat)->nat{
    f::sum(p.samples*p.samples,|u:nat|layer(p,v,r,b,i,u))
}
pub open spec fn count(p:Population,v:first::Vote,r:Reference,b:Branch)->nat{
    f::sum(p.contexts,|i:nat|top(p,v,r,b,i))
}
pub open spec fn game(b:Branch)->k::Game{if b is Related{k::Game::ExtractReal}else{k::Game::ExtractRF}}
pub proof fn endpoint(base:Population,v:first::Vote,r:Reference,b:Branch,i:nat,u:nat,t:nat,j:nat)
    requires !(b is Independent),
    ensures ({let p=first::experiment(base,v);leaf(p,v,r,b,i,u,t,j)==p.mark(i,u,game(b),t)}),
{
    let p=first::experiment(base,v);let q=p.setup(u);direct::one(q,p.h,k::deck(1,t),game(b),i);
    match b{Branch::Related=>{},Branch::Uniform=>{},_=>{}}
}
proof fn constant(p:Population,base:Population,v:first::Vote,r:Reference,b:Branch,i:nat,u:nat,t:nat)
    requires !(b is Independent),p==first::experiment(base,v),
    ensures cell(p,v,r,b,i,u,t)==r.size*p.mark(i,u,game(b),t),
{
    let g=game(b);let c=p.mark(i,u,g,t);let fun=|j:nat|leaf(p,v,r,b,i,u,t,j);
    assert forall|j:nat|j<r.size implies #[trigger] fun(j)==c by{endpoint(base,v,r,b,i,u,t,j);}
    s::ext(r.size,fun,|_:nat|c);s::constant(r.size,c);
}
proof fn over_deck(p:Population,base:Population,v:first::Vote,r:Reference,b:Branch,i:nat,u:nat)
    requires !(b is Independent),p==first::experiment(base,v),
    ensures layer(p,v,r,b,i,u)==r.size*f::sum(k::space(1),|t:nat|p.mark(i,u,game(b),t)),
{
    let g=game(b);let a=|t:nat|cell(p,v,r,b,i,u,t);let y=|t:nat|p.mark(i,u,g,t);
    assert forall|t:nat|t<k::space(1) implies #[trigger] a(t)==r.size*y(t) by{constant(p,base,v,r,b,i,u,t);}
    s::ext(k::space(1),a,|t:nat|r.size*y(t));s::scale(k::space(1),r.size,y);
}
proof fn over_keys(p:Population,base:Population,v:first::Vote,r:Reference,b:Branch,i:nat)
    requires !(b is Independent),p==first::experiment(base,v),
    ensures top(p,v,r,b,i)==r.size*p.by_key(i,game(b)),
{
    let g=game(b);let n=p.samples*p.samples;let a=|u:nat|layer(p,v,r,b,i,u);let y=|u:nat|f::sum(k::space(1),|t:nat|p.mark(i,u,g,t));
    assert forall|u:nat|u<n implies #[trigger] a(u)==r.size*y(u) by{over_deck(p,base,v,r,b,i,u);}
    s::ext(n,a,|u:nat|r.size*y(u));s::scale(n,r.size,y);
    assert(p.by_key(i,g)==f::sum(n,y));
}
proof fn endpoints(base:Population,v:first::Vote,r:Reference,b:Branch)
    requires !(b is Independent),
    ensures ({let p=first::experiment(base,v);count(p,v,r,b)==r.size*p.votes(game(b))}),
{
    let p=first::experiment(base,v);let g=game(b);let a=|i:nat|top(p,v,r,b,i);let y=|i:nat|p.by_key(i,g);
    assert forall|i:nat|i<p.contexts implies #[trigger] a(i)==r.size*y(i) by{over_keys(p,base,v,r,b,i);}
    s::ext(p.contexts,a,|i:nat|r.size*y(i));s::scale(p.contexts,r.size,y);
}
pub open spec fn deviations(base:Population,v:first::Vote,r:Reference)->nat{
    let p=first::experiment(base,v);let a=count(p,v,r,Branch::Related);let b=count(p,v,r,Branch::Independent);let c=count(p,v,r,Branch::Uniform);
    k::gap(a,b)+k::gap(b,c)
}
pub proof fn split(base:Population,v:first::Vote,r:Reference)
    ensures r.size*first::experiment(base,v).residual()<=deviations(base,v,r),
{
    let p=first::experiment(base,v);let a=count(p,v,r,Branch::Related);let b=count(p,v,r,Branch::Independent);let c=count(p,v,r,Branch::Uniform);
    endpoints(base,v,r,Branch::Related);endpoints(base,v,r,Branch::Uniform);
    let x=p.votes(k::Game::ExtractReal);let y=p.votes(k::Game::ExtractRF);
    c::scaled(x,y,r.size);
    assert(k::gap(a,c)==r.size*k::gap(x,y));
    assert(k::gap(a,c)<=k::gap(a,b)+k::gap(b,c));
}
// Distinct public known-salt extractor and ordinary secret-key expansion charges.
pub open spec fn upper<N:noise::Primitives>(base:Population,x:o::Callers,b:bool,r:Reference)->nat{
    let v=o::test::<N>(base.group,x,b);let p=first::experiment(base,v);
    deviations(base,v,r)+r.size*k::gap(p.votes(k::Game::ExpandReal(0)),p.votes(k::Game::ExpandRF(0)))
}
pub open spec fn budget(scale: nat, first: nat, second: nat, rest: nat) -> nat {
    scale * (first + second) + rest
}

proof fn combine_charges(n: nat, scale: nat, left: nat, right: nat, left_cap: nat, right_cap: nat, rest: nat)
    requires n * left <= left_cap, n * right <= right_cap,
    ensures n * (scale * (left + right) + rest) <= budget(scale, left_cap, right_cap, n * rest),
{
    let n = n as int;
    let scale = scale as int;
    let arms = (left + right) as int;
    let product = n * arms;
    let cap = (left_cap + right_cap) as int;
    lemma_mul_is_distributive_add(n, left as int, right as int);
    assert(product <= cap);
    lemma_mul_inequality(product, cap, scale);
    lemma_mul_is_commutative(product, scale);
    lemma_mul_is_commutative(cap, scale);
    lemma_mul_is_associative(n, scale, arms);
    lemma_mul_is_associative(n, arms, scale);
    lemma_mul_is_commutative(scale, arms);
    lemma_mul_is_distributive_add(n, scale * arms, rest as int);
}

pub proof fn fee<N:noise::Primitives>(a:two::Start,y:st::Policies,r:Reference)
    requires r.size>0,
    ensures ({let callers=st::callers(a.callers,y);
       r.size*two::fee::<N>(a,y)<=budget(c::real_scale(),upper::<N>(a.law,callers,false,r),
          upper::<N>(a.law,callers,true,r),r.size*(product::unused()*f::sum(a.law.contexts,|i:nat|o::subtotal::<N>(a.law,callers,i))))}),
{
    let x=st::callers(a.callers,y);let n=r.size;let scale=c::real_scale();
    assert forall|b:bool|n*o::charge::<N>(a.law,x,b)<=#[trigger] upper::<N>(a.law,x,b,r) by{
        let v=o::test::<N>(a.law.group,x,b);let p=first::experiment(a.law,v);split(a.law,v,r);
        let expansion=k::gap(p.votes(k::Game::ExpandReal(0)),p.votes(k::Game::ExpandRF(0)));
        lemma_mul_is_distributive_add(n as int,p.residual() as int,expansion as int);
    }
    let l=o::charge::<N>(a.law,x,false);let v=o::charge::<N>(a.law,x,true);
    let b=upper::<N>(a.law,x,false,r);let e=upper::<N>(a.law,x,true,r);
    let w=f::sum(a.law.contexts,|i:nat|o::subtotal::<N>(a.law,x,i));let u=product::unused();
    combine_charges(n,scale,l,v,b,e,u*w);
}
pub proof fn worker_cap<N:noise::Primitives>(a:two::Start,y:st::Policies,r:Reference,d:nat,cap:nat)
    requires r.size>0,({let callers=st::callers(a.callers,y);
        let expanded=budget(c::real_scale(),upper::<N>(a.law,callers,false,r),upper::<N>(a.law,callers,true,r),
            r.size*(product::unused()*f::sum(a.law.contexts,|i:nat|o::subtotal::<N>(a.law,callers,i))));
        d*expanded<=r.size*(two::scale()*roster::support::worker_mass(a.law)*cap)}),
    ensures d*two::fee::<N>(a,y)<=two::scale()*roster::support::worker_mass(a.law)*cap,
{
    fee::<N>(a,y,r);let callers=st::callers(a.callers,y);
    let expanded=budget(c::real_scale(),upper::<N>(a.law,callers,false,r),upper::<N>(a.law,callers,true,r),
            r.size*(product::unused()*f::sum(a.law.contexts,|i:nat|o::subtotal::<N>(a.law,callers,i))));
    let target=two::scale()*roster::support::worker_mass(a.law)*cap;
    let n = r.size as int;
    let cost = two::fee::<N>(a,y) as int;
    let d = d as int;
    let expanded = expanded as int;
    let target = target as int;
    lemma_mul_inequality(n * cost, expanded, d);
    lemma_mul_is_associative(n, cost, d);
    lemma_mul_is_commutative(cost, d);
    lemma_mul_is_commutative(expanded, d);
    assert(n * (d * cost) <= n * target);
    lemma_mul_is_commutative(n, d * cost);
    lemma_mul_is_commutative(n, target);
    lemma_mul_inequality_converse(d * cost, target, n);
}
// A black-box separation for the proposed replacement by a random *secret-key* PRF.
// This is an alternative family, never the implementation of HMAC-SHA256.
pub open spec fn modified(h:k::Hmac)->k::Hmac{
    |key:k::Bytes,msg:k::Bytes|if key==first::initial()@{s::word(0)}else{h(key,msg)}
}
pub open spec fn bit(x:bool)->nat{if x{1}else{0}}
pub open spec fn ordinary(h:k::Hmac,test:spec_fn(k::Oracle)->bool)->nat{
    f::sum(s::width(),|i:nat|bit(test(k::keyed(h,s::word(i)))))
}
proof fn exceptional(n:nat,id:nat,a:spec_fn(nat)->nat,b:spec_fn(nat)->nat)
    requires forall|i:nat|i<n ==> (#[trigger] a(i)<=1 && b(i)<=1 && (i!=id ==> a(i)==b(i))),
    ensures k::gap(f::sum(n,a),f::sum(n,b)) <= if id<n{1nat}else{0nat},decreases n,
{
    if n>0{let j=(n-1) as nat;exceptional(j,id,a,b);
        if j==id{assert(a(j)<=1 && b(j)<=1);}else{assert(a(j)==b(j));}}
}
pub proof fn single_key(h:k::Hmac,t:spec_fn(k::Oracle)->bool)
    ensures k::gap(ordinary(h,t),ordinary(modified(h),t))<=1,
        forall|point:k::Bytes| #[trigger] modified(h)(first::initial()@,point)==s::word(0),
{
    let a=|i:nat|bit(t(k::keyed(h,s::word(i))));let b=|i:nat|bit(t(k::keyed(modified(h),s::word(i))));
    let id=f::rank(first::initial()@);let n=s::width();
    assert forall|i:nat|i<n implies (#[trigger] a(i)<=1 && b(i)<=1 && (i!=id ==> a(i)==b(i))) by{
        f::rank_roundtrip(i,32);
        if i!=id{assert(s::word(i)!=first::initial()@);
            assert(k::keyed(h,s::word(i)) =~= k::keyed(modified(h),s::word(i)));}
    }
    exceptional(n,id,a,b);
}
proof fn zero_count(n:nat)
    requires n<=s::width(),
    ensures f::sum(n,|i:nat|bit(s::word(i)==s::word(0)))==(if n>0{1nat}else{0nat}),decreases n,
{
    if n>0{let j=(n-1) as nat;zero_count(j);f::rank_roundtrip(j,32);f::rank_roundtrip(0,32);}
}
pub proof fn public_key(h:k::Hmac,point:k::Bytes)
    ensures ({let n=s::width();let test=|x:k::Bytes|x==s::word(0);
        &&& test(modified(h)(first::initial()@,point))
        &&& f::sum(n,|i:nat|bit(test(s::word(i))))==1
        &&& k::gap(n*bit(test(modified(h)(first::initial()@,point))),f::sum(n,|i:nat|bit(test(s::word(i)))))==n-1
    }),
{
    s::word_mass();zero_count(s::width());let test=|x:k::Bytes|x==s::word(0);
    assert((|i:nat|bit(test(s::word(i)))) =~= (|i:nat|bit(s::word(i)==s::word(0))));
    assert(f::sum(s::width(),|i:nat|bit(test(s::word(i))))==1);
}
}
