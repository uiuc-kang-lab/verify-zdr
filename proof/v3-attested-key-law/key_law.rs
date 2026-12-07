//! Honest enrolled Noise NK through the final chaining key and the two reached flights.
use vstd::prelude::*;
use crate::{first,direct,product,probability::Population,experiment::{Group,Point},finite as f,
    odh_traffic as o,continuation as c,second_mix as mix,split_law as s,reduction as hk,
    stopped as st,traffic as t,noise};
use confined_boundary::effects;
verus! {
pub type Bytes=Seq<u8>;
pub struct Outcome<S> {pub signer:S,pub public:st::History,pub key:Option<Bytes>}
pub type Vote<S>=spec_fn(Outcome<S>)->bool;
#[verifier::reject_recursive_types(S)]
pub struct Start<S> {pub caller:o::Caller,pub policy:st::Policy,pub issue:spec_fn(Point)->(S,Option<Bytes>)}
pub type Plans<S>=spec_fn(nat)->Start<S>;
pub open spec fn deliver<S>(x:Start<S>,n:first::Powers,first:Bytes,second:Bytes,ck:Bytes)->Outcome<S> {
    let issuance=(x.issue)(n.1);
    let p=st::Policy{offer:|key:Point|(x.issue)(key).1,..x.policy};
    let offer=st::offered(p,n.1);
    if !st::accept(p,n.1,offer){Outcome{signer:issuance.0,public:offer,key:None}}
    else {
        let h=st::first_read(p,offer,first);
        if h.first!=Some(effects::frame(first)){Outcome{signer:issuance.0,public:h,key:None}}
        else {
            let h=st::second_read(p,h,second);
            Outcome{signer:issuance.0,public:h,key:if h.second==Some(effects::frame(second)){Some(ck)}else{None}}
        }
    }
}
pub open spec fn output<P:noise::Primitives,S>(g:Group,x:Start<S>,n:first::Powers,first_key:Bytes,pair:hk::Pair)->Outcome<S> {
    let z=o::flight::<P>(g,x.caller,n,first_key);
    deliver(x,n,o::packet::<P>(x.caller,n,first_key),mix::flight::<P>(z.public,z.prior,pair),pair.0)
}
pub open spec fn end_vote<P:noise::Primitives,S>(g:Group,x:Start<S>,n:first::Powers,first_key:Bytes,v:Vote<S>)->s::Vote {
    |p:hk::Pair|v(output::<P,S>(g,x,n,first_key,p))
}
pub open spec fn start_vote<P:noise::Primitives,S>(g:Group,plans:Plans<S>,v:Vote<S>)->first::Vote {
    |i:nat,n:first::Powers,p:hk::Pair|{
        let x=plans(i);let z=o::flight::<P>(g,x.caller,n,p.1);
        end_vote::<P,S>(g,x,n,p.1,v)(mix::derive(mix::mac::<P>(),p.0,z.input))
    }
}
pub open spec fn count<P:noise::Primitives,S>(base:Population,plans:Plans<S>,v:Vote<S>,original:bool)->nat {
    let b=start_vote::<P,S>(base.group,plans,v);product::direct(first::experiment(base,b),b,original)
}
pub open spec fn first_cost<P:noise::Primitives,S>(base:Population,plans:Plans<S>,v:Vote<S>)->nat {
    let p=first::experiment(base,start_vote::<P,S>(base.group,plans,v));
    p.residual()+hk::gap(p.votes(hk::Game::ExpandReal(0)),p.votes(hk::Game::ExpandRF(0)))
}
pub proof fn target<P:noise::Primitives,S>(p:Population,l:Plans<S>,v:Vote<S>)
    requires direct::represented(p),p.h==mix::mac::<P>(),
    ensures t::dist(hk::space(1)*count::<P,S>(p,l,v,true),product::unused()*count::<P,S>(p,l,v,false))<=first_cost::<P,S>(p,l,v),
{
    let test=start_vote::<P,S>(p.group,l,v);let next=first::experiment(p,test);
    assert forall|u:nat|u<next.samples*next.samples implies {
        let setup=next.setup(u);let keys=setup.keys;let names=setup.public().names;
        let z=#[trigger] next.group.shared(next.setup(u).keys);
        &&& z==(next.group.dh)(keys.b,names.0) && (next.group.encode)(z).len()==32
    } by {
        assert(next.setup(u).keys==p.setup(u).keys && next.setup(u).public().names==p.setup(u).public().names);
        assert((p.group.encode)(p.group.shared(p.setup(u).keys)).len()==32);
    }
    direct::finite_bound(p,test);
}
pub open spec fn real<P:noise::Primitives,S>(g:Group,x:Start<S>,n:first::Powers,j:nat,v:Vote<S>)->nat {
    let z=o::flight::<P>(g,x.caller,n,s::word(j));
    mix::real(mix::mac::<P>(),z.input,end_vote::<P,S>(g,x,n,s::word(j),v))
}
pub open spec fn ideal<P:noise::Primitives,S>(g:Group,x:Start<S>,n:first::Powers,j:nat,v:Vote<S>)->nat {
    s::product(end_vote::<P,S>(g,x,n,s::word(j),v))
}
pub open spec fn second_cost<P:noise::Primitives,S>(g:Group,x:Start<S>,n:first::Powers,j:nat,v:Vote<S>)->nat {
    let z=o::flight::<P>(g,x.caller,n,s::word(j));
    mix::cost(mix::mac::<P>(),z.input,end_vote::<P,S>(g,x,n,s::word(j),v))
}
pub open spec fn row(g:Group,x:o::Caller,n:first::Powers)->bool {(g.encode)((g.dh)(x.ephemeral,n.0)).len()==32}
pub open spec fn legal<S>(base:Population,l:Plans<S>)->bool {
    forall|i:nat,u:nat|i<base.contexts && u<base.samples*base.samples ==>
        #[trigger] row(base.group,l(i).caller,base.setup(u).public().names)
}
pub proof fn second<P:noise::Primitives,S>(g:Group,x:Start<S>,n:first::Powers,j:nat,v:Vote<S>)
    requires row(g,x.caller,n),
    ensures ({
        let w=s::width();
        &&& t::dist(w*w*w*real::<P,S>(g,x,n,j,v),w*w*ideal::<P,S>(g,x,n,j,v))<=second_cost::<P,S>(g,x,n,j,v)
    }),
{
    let key=s::word(j);let z=o::flight::<P>(g,x.caller,n,key);
    mix::bound(mix::mac::<P>(),z.input,end_vote::<P,S>(g,x,n,key,v));
}
pub open spec fn hidden<P:noise::Primitives,S>(g:Group,x:Start<S>,n:first::Powers,a:Bytes,b:Bytes,ck:Bytes)->Outcome<S> {
    output::<P,S>(g,x,n,a,(ck,b))
}
// The same issuer state and public transcript survive a change of the final key.
// A host that stops early sees precisely its reached prefix and receives no key.
pub proof fn independent<P:noise::Primitives,S>(g:Group,x:Start<S>,n:first::Powers,a:Bytes,b:Bytes,k:Bytes,l:Bytes)
    ensures ({
        let one=hidden::<P,S>(g,x,n,a,b,k);let two=hidden::<P,S>(g,x,n,a,b,l);
        &&& one.public==two.public && one.signer==two.signer && one.signer==(x.issue)(n.1).0
        &&& one.key.is_some()==two.key.is_some()
        &&& one.key.is_some() ==> one.key==Some(k) && two.key==Some(l)
    }),
{}
pub open spec fn fold(p:Population,q:spec_fn(nat,nat)->nat)->nat {
    f::sum(p.contexts,|i:nat|(p.weight)(i)*f::sum(p.samples*p.samples,|u:nat|q(i,u)))
}
pub open spec fn mid<P:noise::Primitives,S>(p:Population,l:Plans<S>,v:Vote<S>,i:nat,u:nat)->nat {
    let n=p.setup(u).public().names;f::sum(s::width(),|j:nat|real::<P,S>(p.group,l(i),n,j,v))
}
pub open spec fn later<P:noise::Primitives,S>(p:Population,l:Plans<S>,v:Vote<S>,i:nat,u:nat)->nat {
    let n=p.setup(u).public().names;f::sum(s::width(),|j:nat|ideal::<P,S>(p.group,l(i),n,j,v))
}
pub open spec fn fee<P:noise::Primitives,S>(p:Population,l:Plans<S>,v:Vote<S>,i:nat,u:nat)->nat {
    let n=p.setup(u).public().names;f::sum(s::width(),|j:nat|second_cost::<P,S>(p.group,l(i),n,j,v))
}
pub open spec fn simulated<P:noise::Primitives,S>(p:Population,l:Plans<S>,v:Vote<S>)->nat {
    fold(p,|i:nat,u:nat|later::<P,S>(p,l,v,i,u))
}
pub open spec fn mix_price<P:noise::Primitives,S>(p:Population,l:Plans<S>,v:Vote<S>)->nat {
    fold(p,|i:nat,u:nat|fee::<P,S>(p,l,v,i,u))
}
proof fn regroup<P:noise::Primitives,S>(p:Population,l:Plans<S>,v:Vote<S>,i:nat,u:nat)
    ensures ({
        let test=start_vote::<P,S>(p.group,l,v);let pop=first::experiment(p,test);
        &&& product::draw(pop,test,i,u,false)==(p.weight)(i)*mid::<P,S>(p,l,v,i,u)
    }),
{
    hide(f::sum);hide(s::width);hide(end_vote);hide(o::flight);hide(mix::derive);
    let n=p.setup(u).public().names;let test=start_vote::<P,S>(p.group,l,v);let pop=first::experiment(p,test);
    let one=|z:hk::Pair|test(i,n,z);o::ideal(pop,test,i,u);
    let w=s::width();
    let g=|k:nat,j:nat|s::detect(one,(s::word(k),s::word(j)));
    crate::application::split::transpose(w,w,g);
    let a=|j:nat|f::sum(w,|k:nat|g(k,j));let b=|j:nat|real::<P,S>(p.group,l(i),n,j,v);
    assert forall|j:nat|j<w implies #[trigger] a(j)==b(j) by {
        let z=o::flight::<P>(p.group,l(i).caller,n,s::word(j));let ev=end_vote::<P,S>(p.group,l(i),n,s::word(j),v);
        let src=|k:nat|g(k,j);let dst=|k:nat|s::detect(ev,mix::derive(mix::mac::<P>(),s::word(k),z.input));
        assert(src =~= dst);
    }
    s::ext(w,a,b);
    let x=|k:nat|f::sum(w,|j:nat|g(k,j));let y=|k:nat|f::sum(w,|j:nat|s::detect(one,(s::word(k),s::word(j))));
    assert forall|k:nat|k<w implies #[trigger] x(k)==y(k) by {
        assert((|j:nat|g(k,j)) =~= (|j:nat|s::detect(one,(s::word(k),s::word(j)))));
    }
    s::ext(w,x,y);
    assert(pop.setup(u).public().names==n);
    assert(s::product(one)==mid::<P,S>(p,l,v,i,u));
}
proof fn midpoint<P:noise::Primitives,S>(p:Population,l:Plans<S>,v:Vote<S>)
    ensures count::<P,S>(p,l,v,false)==fold(p,|i:nat,u:nat|mid::<P,S>(p,l,v,i,u)),
{
    hide(mid);hide(start_vote);hide(product::draw);hide(f::sum);
    let test=start_vote::<P,S>(p.group,l,v);let pop=first::experiment(p,test);
    let left=|i:nat|product::by_key(pop,test,i,false);
    let right=|i:nat|(p.weight)(i)*f::sum(p.samples*p.samples,|u:nat|mid::<P,S>(p,l,v,i,u));
    assert forall|i:nat|i<p.contexts implies #[trigger] left(i)==right(i) by {
        let a=|u:nat|product::draw(pop,test,i,u,false);let b=|u:nat|mid::<P,S>(p,l,v,i,u);
        assert forall|u:nat|u<p.samples*p.samples implies #[trigger] a(u)==(p.weight)(i)*b(u) by {regroup::<P,S>(p,l,v,i,u);}
        s::ext(p.samples*p.samples,a,|u:nat|(p.weight)(i)*b(u));s::scale(p.samples*p.samples,(p.weight)(i),b);
    }
    s::ext(p.contexts,left,right);
    assert(count::<P,S>(p,l,v,false)==f::sum(p.contexts,left));
    let val=|i:nat,u:nat|mid::<P,S>(p,l,v,i,u);
    let mapped=|i:nat|(p.weight)(i)*f::sum(p.samples*p.samples,|u:nat|val(i,u));
    assert forall|i:nat| #[trigger] right(i)==mapped(i) by {
        assert((|u:nat|val(i,u)) =~= (|u:nat|mid::<P,S>(p,l,v,i,u)));
    }
    assert(right =~= mapped);
}
pub proof fn folded(p:Population,a:spec_fn(nat,nat)->nat,b:spec_fn(nat,nat)->nat,z:spec_fn(nat,nat)->nat)
    requires forall|i:nat,u:nat| i<p.contexts && u<p.samples*p.samples ==> t::dist(a(i,u),b(i,u))<=#[trigger] z(i,u),
    ensures t::dist(fold(p,a),fold(p,b))<=fold(p,z),
{
    hide(f::sum);
    let n=p.samples*p.samples;
    let x=|i:nat|(p.weight)(i)*f::sum(n,|u:nat|a(i,u));let y=|i:nat|(p.weight)(i)*f::sum(n,|u:nat|b(i,u));
    let q=|i:nat|(p.weight)(i)*f::sum(n,|u:nat|z(i,u));
    assert forall|i:nat|i<p.contexts implies t::dist(x(i),y(i))<=#[trigger] q(i) by {
        c::collect(n,|u:nat|a(i,u),|u:nat|b(i,u),|u:nat|z(i,u),1);
        c::scaled(f::sum(n,|u:nat|a(i,u)),f::sum(n,|u:nat|b(i,u)),(p.weight)(i));
        assert((p.weight)(i)*t::dist(f::sum(n,|u:nat|a(i,u)),f::sum(n,|u:nat|b(i,u)))<=(p.weight)(i)*f::sum(n,|u:nat|z(i,u))) by(nonlinear_arith)
            requires t::dist(f::sum(n,|u:nat|a(i,u)),f::sum(n,|u:nat|b(i,u)))<=f::sum(n,|u:nat|z(i,u));
    }
    c::collect(p.contexts,x,y,q,1);
}
pub proof fn scale_fold(p:Population,a:spec_fn(nat,nat)->nat,k:nat)
    ensures fold(p,|i:nat,u:nat|k*a(i,u))==k*fold(p,a),
{
    let n=p.samples*p.samples;let x=|i:nat|(p.weight)(i)*f::sum(n,|u:nat|k*a(i,u));
    let y=|i:nat|(p.weight)(i)*f::sum(n,|u:nat|a(i,u));
    assert forall|i:nat|i<p.contexts implies #[trigger] x(i)==k*y(i) by {
        let v=|u:nat|a(i,u);let mult=|u:nat|k*v(u);
        assert(mult =~= (|u:nat|k*a(i,u)));
        s::scale(n,k,v);
        assert(x(i)==(p.weight)(i)*(k*f::sum(n,v)));
        assert(y(i)==(p.weight)(i)*f::sum(n,v));
        assert((p.weight)(i)*(k*f::sum(n,|u:nat|a(i,u)))==k*((p.weight)(i)*f::sum(n,|u:nat|a(i,u)))) by(nonlinear_arith);
    }
    s::ext(p.contexts,x,|i:nat|k*y(i));s::scale(p.contexts,k,y);
    let ka=|i:nat,u:nat|k*a(i,u);
    assert forall|i:nat| #[trigger] x(i)==(p.weight)(i)*f::sum(n,|u:nat|ka(i,u)) by {
        assert((|u:nat|ka(i,u)) =~= (|u:nat|k*a(i,u)));
    }
    assert(x =~= (|i:nat|(p.weight)(i)*f::sum(n,|u:nat|ka(i,u))));
    assert(fold(p,ka)==f::sum(p.contexts,x) && fold(p,a)==f::sum(p.contexts,y));
}
pub proof fn sum_ends<P:noise::Primitives,S>(p:Population,l:Plans<S>,v:Vote<S>)
    requires legal(p,l),
    ensures ({
        let w=s::width();&&& t::dist(w*w*w*count::<P,S>(p,l,v,false),w*w*simulated::<P,S>(p,l,v))<=mix_price::<P,S>(p,l,v)
    }),
{
    hide(real);hide(ideal);hide(second_cost);hide(s::width);hide(f::sum);
    let w=s::width();let a=|i:nat,u:nat|mid::<P,S>(p,l,v,i,u);let b=|i:nat,u:nat|later::<P,S>(p,l,v,i,u);
    let z=|i:nat,u:nat|fee::<P,S>(p,l,v,i,u);
    assert forall|i:nat,u:nat|i<p.contexts && u<p.samples*p.samples implies t::dist(w*w*w*a(i,u),w*w*b(i,u))<=#[trigger] z(i,u) by {
        let n=p.setup(u).public().names;let x=l(i);
        let aa=|j:nat|real::<P,S>(p.group,x,n,j,v);let bb=|j:nat|ideal::<P,S>(p.group,x,n,j,v);let zz=|j:nat|second_cost::<P,S>(p.group,x,n,j,v);
        assert forall|j:nat|j<w implies t::dist(w*w*w*aa(j),w*w*bb(j))<=#[trigger] zz(j) by {second::<P,S>(p.group,x,n,j,v);}
        c::collect(w,|j:nat|w*w*w*aa(j),|j:nat|w*w*bb(j),zz,1);
        s::scale(w,w*w*w,aa);s::scale(w,w*w,bb);
    }
    folded(p,|i:nat,u:nat|w*w*w*a(i,u),|i:nat,u:nat|w*w*b(i,u),z);
    scale_fold(p,a,w*w*w);scale_fold(p,b,w*w);midpoint::<P,S>(p,l,v);
}
pub open spec fn ideal_scale()->nat {product::unused()*s::width()*s::width()}
pub open spec fn real_scale()->nat {let w=s::width();w*w*w*hk::space(1)}
pub open spec fn price<P:noise::Primitives,S>(p:Population,l:Plans<S>,v:Vote<S>)->nat {
    let w=s::width();w*w*w*first_cost::<P,S>(p,l,v)+product::unused()*mix_price::<P,S>(p,l,v)
}
pub proof fn one<P:noise::Primitives,S>(p:Population,l:Plans<S>,v:Vote<S>)
    requires direct::represented(p),p.h==mix::mac::<P>(),legal(p,l),
    ensures t::dist(real_scale()*count::<P,S>(p,l,v,true),ideal_scale()*simulated::<P,S>(p,l,v))<=price::<P,S>(p,l,v),
{
    hide(count);hide(simulated);hide(first_cost);hide(mix_price);hide(s::width);hide(product::unused);hide(hk::space);
    target::<P,S>(p,l,v);sum_ends::<P,S>(p,l,v);
    let w=s::width();let j=product::unused();let deck=hk::space(1);
    let a=count::<P,S>(p,l,v,true);let m=count::<P,S>(p,l,v,false);let b=simulated::<P,S>(p,l,v);
    let x=first_cost::<P,S>(p,l,v);let y=mix_price::<P,S>(p,l,v);
    assert(t::dist(deck*a,j*m)<=x && t::dist(w*w*w*m,w*w*b)<=y);
    c::scaled(deck*a,j*m,w*w*w);c::scaled(w*w*w*m,w*w*b,j);
    assert(w*w*w*t::dist(deck*a,j*m)<=w*w*w*x && j*t::dist(w*w*w*m,w*w*b)<=j*y) by(nonlinear_arith)
        requires t::dist(deck*a,j*m)<=x,t::dist(w*w*w*m,w*w*b)<=y;
    assert((w*w*w)*(j*m)==j*((w*w*w)*m) && j*((w*w)*b)==(j*w*w)*b && (w*w*w)*(deck*a)==(w*w*w*deck)*a) by(nonlinear_arith);
}
}
#[path="tickets.rs"]
pub mod tickets;
