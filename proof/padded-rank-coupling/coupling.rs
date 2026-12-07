//! Compare external trial constructors on their common uniform rank space.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{addressed::Address,application as a,bound,forward::PublicPort,joint as g,network_ideal as net,
    noise,offer_buffer as o,order,population as pop,port,queue_game as e,reduction,sampler,schedule as s,traffic,two,weighted,workers as w};
use g::shared_bit as b;
verus! {
pub open spec fn count(n:nat,test:spec_fn(nat)->bool)->nat decreases n {
    if n==0 {0} else {let j=(n-1) as nat;count(j,test)+if test(j){1nat}else{0nat}}
}
pub open spec fn attempts<X>(f:spec_fn(nat)->X,n:nat)->a::Law<X> decreases n {
    if n==0 {seq![]}else{let j=(n-1) as nat;attempts(f,j).push((f(j),1))}
}
proof fn votes<S,C>(world:g::World<S,C,s::Public,g::Bytes,s::Action>,l:a::Law<pop::Outside<S,C>>)
    ensures b::accepts(world,l)==b::passes(l,|t:pop::Outside<S,C>|g::bit(world,t)==1),
{
    let f=|t:pop::Outside<S,C>|g::bit(world,t);let yes=|t:pop::Outside<S,C>|g::bit(world,t)==1;
    assert(f =~= (|t:pop::Outside<S,C>|if yes(t){1nat}else{0nat}));
}
proof fn evaluate<X>(f:spec_fn(nat)->X,n:nat,test:spec_fn(X)->bool)
    ensures b::passes(attempts(f,n),test)==count(n,|j:nat|test(f(j))),decreases n,
{
    if n>0 {let j=(n-1) as nat;evaluate(f,j,test);
        assert(attempts(f,n).drop_last() =~= attempts(f,j));assert(attempts(f,n).last()==(f(j),1nat));}
}
proof fn finite<S,C>(world:g::World<S,C,s::Public,g::Bytes,s::Action>,f:spec_fn(nat)->pop::Outside<S,C>,n:nat)
    ensures b::accepts(world,attempts(f,n))==count(n,|j:nat|g::bit(world,f(j))==1),
        b::passes(attempts(f,n),|_|true)==n,decreases n,
{
    votes(world,attempts(f,n));evaluate(f,n,|t:pop::Outside<S,C>|g::bit(world,t)==1);
    if n>0 {let j=(n-1) as nat;finite(world,f,j);assert(attempts(f,n).drop_last() =~= attempts(f,j));}
}
pub open spec fn ideal_rank<S,C>(ws:w::Workers,z:s::Schedule,n:nat,x:pop::External<S,C>)->spec_fn(nat)->pop::Outside<S,C>{
    |j:nat|pop::external(ws,z,n,x)(sampler::draw(pop::rows(ws),j).unwrap())
}
proof fn enum_law<X,Y>(l:a::Law<X>,f:spec_fn(X)->Y,m:nat)
    ensures sampler::emitted(l,f,m)==attempts(|j:nat|f(sampler::draw(l,j).unwrap()),m),decreases m,
{if m>0{enum_law(l,f,(m-1) as nat);}}
proof fn baseline<S,C>(world:g::World<S,C,s::Public,g::Bytes,s::Action>,ws:w::Workers,z:s::Schedule,n:nat,x:pop::External<S,C>)
    ensures ({let f=ideal_rank(ws,z,n,x);let m=sampler::mass(pop::rows(ws));
        &&& count(m,|j:nat|g::bit(world,f(j))==1)==b::accepts(world,pop::source(ws,z,n,x))
        &&& m==b::passes(pop::source(ws,z,n,x),|_|true)}),
{
    let l=pop::rows(ws);let m=sampler::mass(l);let f=ideal_rank(ws,z,n,x);
    enum_law(l,pop::external(ws,z,n,x),m);finite(world,f,m);sampler::exterior(ws,z,n,x);
    votes(world,attempts(f,m));votes(world,pop::source(ws,z,n,x));
    let yes=|t:pop::Outside<S,C>|g::bit(world,t)==1;
    assert(b::passes(sampler::trials(ws,z,n,x),yes)==b::passes(pop::source(ws,z,n,x),yes));
}
// A successful-rank exception can be certified from initialization and tape alone.
proof fn perturb(n:nat,left:spec_fn(nat)->bool,right:spec_fn(nat)->bool,bad:spec_fn(nat)->bool)
    requires forall|j:nat|j<n && !#[trigger] bad(j) ==> left(j)==right(j),
    ensures count(n,left)<=count(n,right)+count(n,bad),count(n,right)<=count(n,left)+count(n,bad),decreases n,
{if n>0{let j=(n-1) as nat;perturb(j,left,right,bad);assert(!bad(j) ==> left(j)==right(j));}}
pub open spec fn different<T>(f:spec_fn(nat)->T,h:spec_fn(nat)->T)->spec_fn(nat)->bool{ |j:nat|f(j)!=h(j) }
pub open spec fn tail(m:nat,left:spec_fn(nat)->bool,right:spec_fn(nat)->bool)->spec_fn(nat)->bool{
    |i:nat|left(m+i)!=right(m+i)
}
proof fn tails(m:nat,extra:nat,left:spec_fn(nat)->bool,right:spec_fn(nat)->bool)
    ensures count(m+extra,left)+count(m,right)<=count(m+extra,right)+count(m,left)+count(extra,tail(m,left,right)),
        count(m+extra,right)+count(m,left)<=count(m+extra,left)+count(m,right)+count(extra,tail(m,left,right)),decreases extra,
{if extra>0{let i=(extra-1) as nat;tails(m,i,left,right);assert(tail(m,left,right)(i)==(left(m+i)!=right(m+i)));}}
proof fn combine(k:nat,l:nat,r:nat,a:nat,b:nat,x:nat,y:nat,lr:nat,rr:nat,t:nat)
    requires a<=l+lr,l<=a+lr,b<=r+rr,r<=b+rr,x+b<=y+a+t,y+a<=x+b+t,
    ensures traffic::dist(k*x,k*y)<=traffic::dist(k*l,k*r)+k*(lr+rr+t),
{
    assert(x+r<=y+l+(lr+rr+t) && y+l<=x+r+(lr+rr+t));
    assert(k*x+k*r<=k*y+k*l+k*(lr+rr+t) && k*y+k*l<=k*x+k*r+k*(lr+rr+t))
        by(nonlinear_arith) requires x+r<=y+l+(lr+rr+t),y+l<=x+r+(lr+rr+t);
}
pub proof fn application<N:noise::Primitives,P:PublicPort<Command=port::Command,Reply=port::Reply>,D:Hash,S,C>(
    deployed:g::World<S,C,s::Public,g::Bytes,s::Action>,x:pop::External<S,C>,y:bound::Setup<P>,rules:o::Rules,
    sources:s::Sources,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,n:nat,safe:spec_fn(w::Rows)->bool,
    actual:spec_fn(nat)->pop::Outside<S,C>,sim:spec_fn(nat)->pop::Outside<net::State<P>,net::Coin>,extra:nat)
    requires ({let ws=s::roster::<D>(sources,idx,q,z,n);
        weighted::supported::<N>(ws) && roster::support::mass(ws)>0 && weighted::certifies::<N,P,D>(ws,idx,q,z,n,y,rules,safe)}),
    ensures ({let ws=s::roster::<D>(sources,idx,q,z,n);let law=pop::rows(ws);let m=sampler::mass(law);let k=two::scale();
        let target=net::world::<P,D>(idx,port::generator::<P>(rules));
        let one=attempts(actual,m+extra);let two=attempts(sim,m+extra);
        let dr=count(m,different(actual,ideal_rank(ws,z,n,x)));let di=count(m,different(sim,ideal_rank(ws,z,n,bound::exterior(q,y))));
        let stop=count(extra,tail(m,|j:nat|g::bit(deployed,actual(j))==1,|j:nat|g::bit(target,sim(j))==1));
        let residual=b::loss(deployed,order::world::<D>(),pop::pairs::<N,S,C>(ws,idx,q,z,n,true,x));
        let fee=b::passes(law,reduction::early_path::<N,D>(ws,idx,q,z,n));let rest=b::passes(law,|u:w::Rows|!safe(u));
        &&& b::passes(one,|_|true)==m+extra && b::passes(two,|_|true)==m+extra
        &&& traffic::dist(k*b::accepts(deployed,one),k*b::accepts(target,two))<=
            w::cost::<N>(ws,s::tester::<D>(idx,q,z,n))+k*(residual+fee+rest)+k*(dr+di+stop)
    }),
{
    hide(b::loss);hide(b::passes);hide(b::accepts);hide(traffic::dist);hide(w::cost);hide(s::roster);hide(pop::rows);
    hide(port::generator);hide(net::world);hide(order::world);hide(s::tester);hide(count);
    let ws=s::roster::<D>(sources,idx,q,z,n);let m=sampler::mass(pop::rows(ws));let k=two::scale();
    let target=net::world::<P,D>(idx,port::generator::<P>(rules));let other=bound::exterior(q,y);
    let f=ideal_rank(ws,z,n,x);let h=ideal_rank(ws,z,n,other);
    let left=|j:nat|g::bit(deployed,actual(j))==1;let right=|j:nat|g::bit(target,sim(j))==1;
    let l=|j:nat|g::bit(deployed,f(j))==1;let r=|j:nat|g::bit(target,h(j))==1;
    baseline(deployed,ws,z,n,x);baseline(target,ws,z,n,other);
    perturb(m,left,l,different(actual,f));perturb(m,right,r,different(sim,h));
    finite(deployed,actual,m+extra);finite(target,sim,m+extra);tails(m,extra,left,right);
    combine(k,count(m,l),count(m,r),count(m,left),count(m,right),count(m+extra,left),count(m+extra,right),
        count(m,different(actual,f)),count(m,different(sim,h)),count(extra,tail(m,left,right)));
    reduction::deployment::<N,P,D,S,C>(deployed,x,y,rules,sources,idx,q,z,n,safe);
}
}
