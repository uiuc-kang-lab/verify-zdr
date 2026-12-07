//! Two stopped NK starts with one evolving issuer and an adaptive public launch.
use vstd::prelude::*;
use crate::{key_law as law,key_law::tickets as bank,probability::Population,first,experiment::Point,
    finite as f,continuation as c,second_mix as mix,split_law as s,traffic as t,noise,odh_traffic as o,
    stopped as st,duplex as d,selected::Send,traffic_keys as keys};
verus! {
pub struct Prefix {pub handshake:st::History,pub request:d::Frame}
pub struct Rules<Q> {pub caller:o::Caller,pub policy:st::Policy,pub claim:Q}
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(Q)]
pub struct Pair<S,Q> {
    pub state:S,pub issue:spec_fn(S,Q,Point)->(S,Option<law::Bytes>),
    pub outer:spec_fn(nat)->Rules<Q>,pub inner:spec_fn(Prefix,nat)->Rules<Q>,pub launch:spec_fn(Prefix)->bool,
    pub request:spec_fn(st::History)->Option<Send>,pub arm:bool,
}
pub type Judge<S>=spec_fn(law::Outcome<S>,Option<law::Outcome<S>>)->bool;
pub open spec fn start<S,Q>(p:Pair<S,Q>,state:S,r:Rules<Q>)->law::Start<S> {
    law::Start{caller:r.caller,policy:r.policy,issue:|point:Point|(p.issue)(state,r.claim,point)}
}
pub open spec fn outer<S,Q>(p:Pair<S,Q>)->law::Plans<S> {|i:nat|start(p,p.state,(p.outer)(i))}
pub open spec fn prefix<P:noise::Primitives,S,Q>(p:Pair<S,Q>,out:law::Outcome<S>)->Prefix {
    Prefix{handshake:out.public,request:match out.key {Some(ck)=>keys::wire((p.request)(out.public),p.arm,
        s::derive(mix::mac::<P>(),ck).0),None=>None}}
}
pub open spec fn inner<P:noise::Primitives,S,Q>(p:Pair<S,Q>,out:law::Outcome<S>)->law::Plans<S> {
    |i:nat|start(p,out.signer,(p.inner)(prefix::<P,S,Q>(p,out),i))
}
pub open spec fn after<P:noise::Primitives,S,Q>(b:Population,p:Pair<S,Q>,v:Judge<S>,out:law::Outcome<S>,j:nat,actual:bool)->bool {
    if (p.launch)(prefix::<P,S,Q>(p,out)) {v(out,Some(bank::run::<P,S>(b,inner::<P,S,Q>(p,out),j,actual)))}
    else {v(out,None)}
}
pub open spec fn test_outer<P:noise::Primitives,S,Q>(b:Population,p:Pair<S,Q>,v:Judge<S>,j:nat)->law::Vote<S> {
    |out:law::Outcome<S>|after::<P,S,Q>(b,p,v,out,j,true)
}
pub open spec fn test_inner<S>(out:law::Outcome<S>,v:Judge<S>)->law::Vote<S> {|y:law::Outcome<S>|v(out,Some(y))}
pub open spec fn get<P:noise::Primitives,S,Q>(a:Population,p:Pair<S,Q>,i:nat,actual:bool)->law::Outcome<S> {
    bank::run::<P,S>(a,outer(p),i,actual)
}
pub open spec fn score<P:noise::Primitives,S,Q>(a:Population,b:Population,p:Pair<S,Q>,v:Judge<S>,left:bool,right:bool)->spec_fn(nat,nat)->nat {
    |i:nat,j:nat|t::vote(after::<P,S,Q>(b,p,v,get::<P,S,Q>(a,p,i,left),j,right))
}
pub open spec fn double(a:Population,b:Population,h:spec_fn(nat,nat)->nat)->nat {
    bank::sum(a,|i:nat|bank::sum(b,|j:nat|h(i,j)))
}
pub open spec fn total<P:noise::Primitives,S,Q>(a:Population,b:Population,p:Pair<S,Q>,v:Judge<S>,l:bool,r:bool)->nat {
    double(a,b,score::<P,S,Q>(a,b,p,v,l,r))
}
pub open spec fn outer_price<P:noise::Primitives,S,Q>(a:Population,b:Population,p:Pair<S,Q>,v:Judge<S>,j:nat)->nat {
    law::price::<P,S>(a,outer(p),test_outer::<P,S,Q>(b,p,v,j))
}
pub open spec fn inner_price<P:noise::Primitives,S,Q>(a:Population,b:Population,p:Pair<S,Q>,v:Judge<S>,i:nat)->nat {
    let out=get::<P,S,Q>(a,p,i,false);
    if (p.launch)(prefix::<P,S,Q>(p,out)){law::price::<P,S>(b,inner::<P,S,Q>(p,out),test_inner(out,v))}else{0}
}
pub open spec fn fee<P:noise::Primitives,S,Q>(a:Population,b:Population,p:Pair<S,Q>,v:Judge<S>)->nat {
    bank::sum(b,|j:nat|outer_price::<P,S,Q>(a,b,p,v,j))+bank::sum(a,|i:nat|inner_price::<P,S,Q>(a,b,p,v,i))
}
pub open spec fn admitted<P:noise::Primitives,S,Q>(a:Population,b:Population,p:Pair<S,Q>)->bool {
    &&& crate::direct::represented(a) && crate::direct::represented(b)
    &&& a.h==mix::mac::<P>() && b.h==mix::mac::<P>()
    &&& law::legal(a,outer(p))
    &&& forall|i:nat|i<bank::size(a) && (p.launch)(prefix::<P,S,Q>(p,get::<P,S,Q>(a,p,i,false))) ==>
        law::legal(b,#[trigger] inner::<P,S,Q>(p,get::<P,S,Q>(a,p,i,false)))
}
pub proof fn outer_public<P:noise::Primitives,S,Q>(p:Pair<S,Q>,out:law::Outcome<S>,same:law::Outcome<S>,i:nat,point:Point)
    requires out.public==same.public,out.key==same.key,
    ensures ({
        let x=prefix::<P,S,Q>(p,out);let y=prefix::<P,S,Q>(p,same);let rule=(p.inner)(x,i);
        &&& x==y && (p.launch)(x)==(p.launch)(y)
        &&& (inner::<P,S,Q>(p,out)(i).issue)(point)==(p.issue)(out.signer,rule.claim,point)
    }),
{}
pub proof fn weighted(a:Population,x:spec_fn(nat)->nat,y:spec_fn(nat)->nat,z:spec_fn(nat)->nat,k:nat)
    requires forall|i:nat|i<bank::size(a) ==> t::dist(k*x(i),k*y(i))<=#[trigger] z(i),
    ensures t::dist(k*bank::sum(a,x),k*bank::sum(a,y))<=bank::sum(a,z),
{
    hide(f::sum);hide(bank::weight);hide(bank::size);
    let xx=|i:nat|bank::weight(a,i)*x(i);let yy=|i:nat|bank::weight(a,i)*y(i);let zz=|i:nat|bank::weight(a,i)*z(i);
    assert forall|i:nat|i<bank::size(a) implies t::dist(k*xx(i),k*yy(i))<=#[trigger] zz(i) by {
        let w=bank::weight(a,i);
        c::scaled(k*x(i),k*y(i),w);
        assert(w*t::dist(k*x(i),k*y(i))<=w*z(i)) by(nonlinear_arith) requires t::dist(k*x(i),k*y(i))<=z(i);
        assert(w*(k*x(i))==k*(w*x(i)) && w*(k*y(i))==k*(w*y(i))) by(nonlinear_arith);
    }
    c::collect(bank::size(a),xx,yy,zz,k);
}
proof fn exchange(a:Population,b:Population,h:spec_fn(nat,nat)->nat)
    ensures double(a,b,h)==bank::sum(b,|j:nat|bank::sum(a,|i:nat|h(i,j))),
{
    hide(bank::size);hide(bank::weight);hide(f::sum);
    let n=bank::size(a);let m=bank::size(b);let v=|i:nat,j:nat|bank::weight(a,i)*(bank::weight(b,j)*h(i,j));
    let left=|i:nat|bank::weight(a,i)*bank::sum(b,|j:nat|h(i,j));
    let rr=|j:nat|bank::weight(b,j)*bank::sum(a,|i:nat|h(i,j));
    let lx=|i:nat|f::sum(m,|j:nat|v(i,j));let rx=|j:nat|f::sum(n,|i:nat|v(i,j));
    assert forall|i:nat|i<n implies #[trigger] lx(i)==left(i) by {
        let u=|j:nat|bank::weight(b,j)*h(i,j);assert(bank::sum(b,|j:nat|h(i,j))==f::sum(m,u)) by {assert((|j:nat|bank::weight(b,j)*(|jj:nat|h(i,jj))(j)) =~= u);}s::scale(m,bank::weight(a,i),u);
        assert((|j:nat|v(i,j)) =~= (|j:nat|bank::weight(a,i)*u(j)));
    }
    assert forall|j:nat|j<m implies #[trigger] rx(j)==rr(j) by {
        let u=|i:nat|bank::weight(a,i)*h(i,j);assert(bank::sum(a,|i:nat|h(i,j))==f::sum(n,u)) by {assert((|i:nat|bank::weight(a,i)*(|ii:nat|h(ii,j))(i)) =~= u);}let w=bank::weight(b,j);s::scale(n,w,u);
        assert forall|i:nat| #[trigger] v(i,j)==w*u(i) by {
            assert(bank::weight(a,i)*(w*h(i,j))==w*(bank::weight(a,i)*h(i,j))) by(nonlinear_arith);
        }
        assert((|i:nat|v(i,j)) =~= (|i:nat|w*u(i)));
    }
    let outer=|i:nat|bank::sum(b,|j:nat|h(i,j));let inner=|j:nat|bank::sum(a,|i:nat|h(i,j));
    assert((|i:nat|bank::weight(a,i)*outer(i)) =~= left);
    assert((|j:nat|bank::weight(b,j)*inner(j)) =~= rr);
    assert(double(a,b,h)==f::sum(n,left));
    assert(bank::sum(b,inner)==f::sum(m,rr));
    s::ext(n,left,lx);s::ext(m,rr,rx);crate::application::split::transpose(n,m,v);
}
pub proof fn sequential<P:noise::Primitives,S,Q>(a:Population,b:Population,p:Pair<S,Q>,v:Judge<S>)
    requires admitted::<P,S,Q>(a,b,p),
    ensures ({
        let d=law::ideal_scale();
        &&& t::dist(d*total::<P,S,Q>(a,b,p,v,true,true),d*total::<P,S,Q>(a,b,p,v,false,false))<=fee::<P,S,Q>(a,b,p,v)
    }),
{
    hide(law::price);hide(law::ideal_scale);hide(get);hide(bank::run);hide(bank::size);hide(bank::sum);
    let sc=law::ideal_scale();let done=score::<P,S,Q>(a,b,p,v,true,true);
    let mixed=score::<P,S,Q>(a,b,p,v,false,true);let sim=score::<P,S,Q>(a,b,p,v,false,false);
    let x=|j:nat|bank::sum(a,|i:nat|done(i,j));let y=|j:nat|bank::sum(a,|i:nat|mixed(i,j));
    let z=|j:nat|outer_price::<P,S,Q>(a,b,p,v,j);
    assert forall|j:nat|j<bank::size(b) implies t::dist(sc*x(j),sc*y(j))<=#[trigger] z(j) by {
        let vv=test_outer::<P,S,Q>(b,p,v,j);
        let l=|i:nat|t::vote(vv(bank::run::<P,S>(a,outer(p),i,true)));
        let r=|i:nat|t::vote(vv(bank::run::<P,S>(a,outer(p),i,false)));
        assert((|i:nat|done(i,j)) =~= l) by {reveal(get);}
        assert((|i:nat|mixed(i,j)) =~= r) by {reveal(get);}
        bank::single::<P,S>(a,outer(p),vv);
    }
    weighted(b,x,y,z,sc);exchange(a,b,done);exchange(a,b,mixed);
    let l=|i:nat|bank::sum(b,|j:nat|mixed(i,j));let r=|i:nat|bank::sum(b,|j:nat|sim(i,j));
    let q=|i:nat|inner_price::<P,S,Q>(a,b,p,v,i);
    assert forall|i:nat|i<bank::size(a) implies t::dist(sc*l(i),sc*r(i))<=#[trigger] q(i) by {
        let out=get::<P,S,Q>(a,p,i,false);
        if (p.launch)(prefix::<P,S,Q>(p,out)) {
            let pp=inner::<P,S,Q>(p,out);let vv=test_inner(out,v);
            assert((|j:nat|mixed(i,j)) =~= (|j:nat|t::vote(vv(bank::run::<P,S>(b,pp,j,true)))));
            assert((|j:nat|sim(i,j)) =~= (|j:nat|t::vote(vv(bank::run::<P,S>(b,pp,j,false)))));
            bank::single::<P,S>(b,pp,vv);
        }else{assert((|j:nat|mixed(i,j)) =~= (|j:nat|sim(i,j)));}
    }
    weighted(a,l,r,q,sc);
}

// The same hidden setup row supplies issuer state, caller choices and policy in both games.
pub proof fn prior<P:noise::Primitives,S,Q>(n:nat,plans:spec_fn(nat)->Pair<S,Q>,weight:spec_fn(nat)->nat,
    a:Population,b:Population,v:Judge<S>)
    requires forall|i:nat|i<n ==> admitted::<P,S,Q>(a,b,#[trigger] plans(i)),
    ensures ({
        let d=law::ideal_scale();let l=|i:nat|weight(i)*total::<P,S,Q>(a,b,plans(i),v,true,true);
        let r=|i:nat|weight(i)*total::<P,S,Q>(a,b,plans(i),v,false,false);
        &&& t::dist(d*f::sum(n,l),d*f::sum(n,r))<=f::sum(n,|i:nat|weight(i)*fee::<P,S,Q>(a,b,plans(i),v))
    }),
{
    hide(total);hide(fee);hide(law::ideal_scale);
    let d=law::ideal_scale();let l=|i:nat|weight(i)*total::<P,S,Q>(a,b,plans(i),v,true,true);
    let r=|i:nat|weight(i)*total::<P,S,Q>(a,b,plans(i),v,false,false);
    let z=|i:nat|weight(i)*fee::<P,S,Q>(a,b,plans(i),v);
    assert forall|i:nat|i<n implies t::dist(d*l(i),d*r(i))<=#[trigger] z(i) by {
        let x=total::<P,S,Q>(a,b,plans(i),v,true,true);let y=total::<P,S,Q>(a,b,plans(i),v,false,false);
        let k=weight(i);let m=fee::<P,S,Q>(a,b,plans(i),v);sequential::<P,S,Q>(a,b,plans(i),v);
        c::scaled(d*x,d*y,k);
        assert(k*t::dist(d*x,d*y)<=k*m) by(nonlinear_arith) requires t::dist(d*x,d*y)<=m;
        assert(k*(d*x)==d*(k*x) && k*(d*y)==d*(k*y)) by(nonlinear_arith);
    }
    c::collect(n,l,r,z,d);
}
}
