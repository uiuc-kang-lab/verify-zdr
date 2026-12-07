//! Construct the exterior trial laws by sampling a single weighted roster row.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{addressed::Address,application as a,bound,forward::PublicPort,joint as g,network_ideal as net,noise,
    offer_buffer as o,population as pop,port,queue_game as e,schedule as s,traffic,two,weighted,workers as w};
use g::shared_bit as b;
verus! {
pub open spec fn mass<X>(l:a::Law<X>)->nat decreases l.len() {
    if l.len()==0 {0} else {mass(l.drop_last())+l.last().1}
}
pub open spec fn draw<X>(l:a::Law<X>,rank:nat)->Option<X> decreases l.len(){
    if l.len()==0 {None}else {
        let previous=mass(l.drop_last());
        if rank<previous {draw(l.drop_last(),rank)}
        else if rank<mass(l) {Some(l.last().0)}else {None}
    }
}
pub proof fn extent<X>(l:a::Law<X>,rank:nat) ensures draw(l,rank).is_some()==(rank<mass(l)),decreases l.len(),
{if l.len()>0 && rank<mass(l.drop_last()){extent(l.drop_last(),rank);}}
pub proof fn interval<X>(l:a::Law<X>,i:int,rank:nat)
    requires 0<=i<l.len(),mass(l.take(i))<=rank<mass(l.take(i))+l[i].1,
    ensures draw(l,rank)==Some(l[i].0) && rank<mass(l),decreases l.len(),
{
    let prev=l.drop_last();
    if i==prev.len() {assert(l.take(i) =~= prev);assert(l[i]==l.last());}
    else {assert(prev.take(i) =~= l.take(i));assert(prev[i]==l[i]);interval(prev,i,rank);}
}
pub open spec fn emitted<X,Y>(l:a::Law<X>,f:spec_fn(X)->Y,n:nat)->a::Law<Y> decreases n {
    if n==0 {seq![]}else {
        let j=(n-1) as nat;
        emitted(l,f,j).push((f(draw(l,j).unwrap()),1))
    }
}
proof fn prefix<X,Y>(l:a::Law<X>,f:spec_fn(X)->Y,n:nat)
    requires l.len()>0,n<=mass(l.drop_last()),
    ensures emitted(l,f,n)==emitted(l.drop_last(),f,n),decreases n,
{if n>0 {prefix(l,f,(n-1) as nat);}}
proof fn tail<X,Y>(l:a::Law<X>,f:spec_fn(X)->Y,test:spec_fn(Y)->bool,n:nat)
    requires l.len()>0,n<=l.last().1,
    ensures ({let start=mass(l.drop_last());
        b::passes(emitted(l,f,start+n),test)==b::passes(emitted(l,f,start),test)
            +if test(f(l.last().0)){n}else{0nat}}),decreases n,
{
    if n>0 {let j=(n-1) as nat;let start=mass(l.drop_last());
        tail(l,f,test,j);
        let seq=emitted(l,f,start+n);
        assert(seq.drop_last() =~= emitted(l,f,start+j));assert(seq.last().1==1);
    }
}
pub proof fn tally<X,Y>(l:a::Law<X>,f:spec_fn(X)->Y,test:spec_fn(Y)->bool)
    ensures b::passes(emitted(l,f,mass(l)),test)==b::passes(g::pushforward(l,f),test),decreases l.len(),
{
    if l.len()>0 {
        let prev=l.drop_last();prefix(l,f,mass(prev));tail(l,f,test,l.last().1);tally(prev,f,test);
        assert(g::pushforward(l,f).drop_last() =~= g::pushforward(prev,f));
    }
}
pub open spec fn trials<S,C>(ws:w::Workers,z:s::Schedule,n:nat,x:pop::External<S,C>)->a::Law<pop::Outside<S,C>>{
    let l=pop::rows(ws);emitted(l,pop::external(ws,z,n,x),mass(l))
}
pub proof fn exterior<S,C>(ws:w::Workers,z:s::Schedule,n:nat,x:pop::External<S,C>)
    ensures b::identical_law(trials(ws,z,n,x),pop::source(ws,z,n,x)),
{
    let l=pop::rows(ws);let f=pop::external(ws,z,n,x);
    assert forall|test:spec_fn(pop::Outside<S,C>)->bool| #[trigger] b::passes(trials(ws,z,n,x),test)
        ==b::passes(pop::source(ws,z,n,x),test) by {tally(l,f,test);}
}
// An out-of-range ticket is a failed draw and stays in the sampling denominator.
pub open spec fn refusals<X>(l:a::Law<X>,width:nat)->nat decreases width{
    if width==0{0}else{let j=(width-1) as nat;refusals(l,j)+if draw(l,j).is_none(){1nat}else{0nat}}
}
pub proof fn refused<X>(l:a::Law<X>,width:nat) ensures refusals(l,width)==(if width<=mass(l){0nat}else{(width-mass(l)) as nat}),decreases width,
{if width>0{let j=(width-1) as nat;extent(l,j);refused(l,j);}}
pub proof fn application<N:noise::Primitives,P:PublicPort<Command=port::Command,Reply=port::Reply>,D:Hash,S,C>(
    deployed:g::World<S,C,s::Public,g::Bytes,s::Action>,x:pop::External<S,C>,y:bound::Setup<P>,rules:o::Rules,
    sources:s::Sources,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,n:nat,safe:spec_fn(w::Rows)->bool)
    requires ({let ws=s::roster::<D>(sources,idx,q,z,n);
        weighted::supported::<N>(ws) && roster::support::mass(ws)>0 && weighted::certifies::<N,P,D>(ws,idx,q,z,n,y,rules,safe)}),
    ensures ({let ws=s::roster::<D>(sources,idx,q,z,n);let k=two::scale();let gen=port::generator::<P>(rules);
        let l=trials(ws,z,n,x);let r=trials(ws,z,n,bound::exterior(q,y));
        let loss=b::loss(deployed,a::world::<D>(),pop::pairs::<N,S,C>(ws,idx,q,z,n,true,x));
        &&& b::passes(l,|_|true)==roster::support::mass(ws) && b::passes(r,|_|true)==roster::support::mass(ws)
        &&& traffic::dist(k*b::accepts(deployed,l),k*b::accepts(net::world::<P,D>(idx,gen),r))<=
            w::cost::<N>(ws,s::tester::<D>(idx,q,z,n))+k*(loss+b::passes(pop::rows(ws),|u:w::Rows|!safe(u)))
    }),
{
    let ws=s::roster::<D>(sources,idx,q,z,n);let other=bound::exterior(q,y);
    exterior(ws,z,n,x);exterior(ws,z,n,other);
    weighted::application::<N,P,D,S,C>(deployed,trials(ws,z,n,x),trials(ws,z,n,other),x,y,rules,sources,idx,q,z,n,safe);
}
// Preserve every excess ticket. Each experiment can have its own failed-draw trial.
pub open spec fn extend<T>(valid:a::Law<T>,failure:spec_fn(nat)->T,extra:nat)->a::Law<T> decreases extra {
    if extra==0 {valid} else {let i=(extra-1) as nat;extend(valid,failure,i).push((failure(i),1))}
}
proof fn add_test<T>(l:a::Law<T>,t:T,vote:spec_fn(T)->bool)
    ensures b::passes(l.push((t,1)),vote)==b::passes(l,vote)+(if vote(t){1nat}else{0nat}),
{
    let more=l.push((t,1));assert(more.drop_last() =~= l);assert(more.last()==(t,1nat));
}
proof fn vote_count<S,C>(world:g::World<S,C,s::Public,g::Bytes,s::Action>,l:a::Law<pop::Outside<S,C>>)
    ensures b::accepts(world,l)==b::passes(l,|t:pop::Outside<S,C>|g::bit(world,t)==1),
{
    let f=|t:pop::Outside<S,C>|g::bit(world,t);
    let vote=|t:pop::Outside<S,C>|g::bit(world,t)==1;
    assert(f =~= (|t:pop::Outside<S,C>|if vote(t){1nat}else{0nat}));
}
proof fn limits<S,C>(world:g::World<S,C,s::Public,g::Bytes,s::Action>,l:a::Law<pop::Outside<S,C>>,
    failure:spec_fn(nat)->pop::Outside<S,C>,extra:nat)
    ensures b::accepts(world,l)<=b::accepts(world,extend(l,failure,extra))<=b::accepts(world,l)+extra,
        b::passes(extend(l,failure,extra),|_|true)==b::passes(l,|_|true)+extra,decreases extra,
{
    if extra>0 {
        let i=(extra-1) as nat;let law=extend(l,failure,extra);let prev=extend(l,failure,i);
        limits(world,l,failure,i);vote_count(world,law);vote_count(world,prev);
        add_test(prev,failure(i),|t:pop::Outside<S,C>|g::bit(world,t)==1);
        add_test(prev,failure(i),|_:pop::Outside<S,C>|true);
    }
}
proof fn change(k:nat,l:nat,r:nat,l2:nat,r2:nat,t:nat)
    requires l<=l2<=l+t,r<=r2<=r+t,
    ensures traffic::dist(k*l2,k*r2)<=traffic::dist(k*l,k*r)+k*t,
{
    assert(k*l<=k*l2<=k*l+k*t && k*r<=k*r2<=k*r+k*t) by(nonlinear_arith)
        requires l<=l2<=l+t,r<=r2<=r+t;
}
pub proof fn attempted<N:noise::Primitives,P:PublicPort<Command=port::Command,Reply=port::Reply>,D:Hash,S,C>(
    deployed:g::World<S,C,s::Public,g::Bytes,s::Action>,x:pop::External<S,C>,y:bound::Setup<P>,rules:o::Rules,
    sources:s::Sources,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,n:nat,safe:spec_fn(w::Rows)->bool,
    extra:nat,real_stop:spec_fn(nat)->pop::Outside<S,C>,ideal_stop:spec_fn(nat)->pop::Outside<net::State<P>,net::Coin>)
    requires ({let ws=s::roster::<D>(sources,idx,q,z,n);
        weighted::supported::<N>(ws) && roster::support::mass(ws)>0 && weighted::certifies::<N,P,D>(ws,idx,q,z,n,y,rules,safe)}),
    ensures ({let ws=s::roster::<D>(sources,idx,q,z,n);let k=two::scale();
        let l=extend(trials(ws,z,n,x),real_stop,extra);let r=extend(trials(ws,z,n,bound::exterior(q,y)),ideal_stop,extra);
        let loss=b::loss(deployed,a::world::<D>(),pop::pairs::<N,S,C>(ws,idx,q,z,n,true,x));
        &&& b::passes(l,|_|true)==roster::support::mass(ws)+extra && b::passes(r,|_|true)==roster::support::mass(ws)+extra
        &&& traffic::dist(k*b::accepts(deployed,l),k*b::accepts(net::world::<P,D>(idx,port::generator::<P>(rules)),r))<=
            w::cost::<N>(ws,s::tester::<D>(idx,q,z,n))+k*(loss+b::passes(pop::rows(ws),|u:w::Rows|!safe(u)))+k*extra
    }),
{
    hide(b::passes);hide(b::accepts);hide(b::loss);hide(port::generator);hide(s::roster);
    hide(pop::pairs);hide(pop::rows);hide(trials);hide(extend);hide(net::world);hide(a::world);
    hide(w::cost);hide(s::tester);hide(traffic::dist);
    let ws=s::roster::<D>(sources,idx,q,z,n);let target=net::world::<P,D>(idx,port::generator::<P>(rules));
    let l=trials(ws,z,n,x);let r=trials(ws,z,n,bound::exterior(q,y));
    application::<N,P,D,S,C>(deployed,x,y,rules,sources,idx,q,z,n,safe);
    limits(deployed,l,real_stop,extra);limits(target,r,ideal_stop,extra);
    change(two::scale(),b::accepts(deployed,l),b::accepts(target,r),
        b::accepts(deployed,extend(l,real_stop,extra)),b::accepts(target,extend(r,ideal_stop,extra)),extra);
}

}
