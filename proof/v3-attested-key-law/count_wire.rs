//! A single cost for two physical stopped source laws and one shared adaptive packet reader.
use vstd::prelude::*;
use crate::{physical_arm as arm,application::{nested,transfer},shared_issuer as h,source_mass as src,
    key_law as law,key_projection as keys,traffic as t,noise,probability::Population,comparison as pkt};
verus! {
pub open spec fn units(a:Population,b:Population)->nat {pkt::real_scale()*law::ideal_scale()*arm::base(a,b)}
pub open spec fn charge<P:noise::Primitives,S,Q,T,J,R>(a:Population,b:Population,l:arm::Arm<S,Q,R>,r:arm::Arm<T,J,R>,
    g:nested::Program,e:transfer::Experiment<R>,m:nat,n:nat)->nat {
    let s=pkt::real_scale();let d=law::ideal_scale();let k=keys::copies(a)*keys::copies(b);let o=transfer::observer(e);
    n*s*arm::price::<P,S,Q,R>(a,b,l,g,e,false,m)+m*s*arm::price::<P,T,J,R>(a,b,r,g,e,true,n)
        +m*n*d*k*(nested::price(g,o,true)+nested::price(g,o,false))
}
proof fn algebra(f:nat,k:nat,p:nat,x:nat,y:nat,m:nat,n:nat,l:nat,r:nat,el:nat,er:nat,packet:nat)
    requires t::dist(f*x,m*(k*l))<=el,t::dist(f*y,n*(k*r))<=er,t::dist(p*l,p*r)<=packet,
    ensures p*f*t::dist(x*n,y*m)<=n*p*el+m*p*er+m*n*k*packet,
{
    let aa=p*f*(x*n);let bb=p*f*(y*m);let lc=m*n*k*(p*l);let rc=m*n*k*(p*r);
    let v=n*p;let w=m*p;let u=m*n*k;
    crate::continuation::scaled(f*x,m*(k*l),v);
    crate::continuation::scaled(f*y,n*(k*r),w);
    crate::continuation::scaled(p*l,p*r,u);
    crate::continuation::scaled(x*n,y*m,p*f);
    assert(v*t::dist(f*x,m*(k*l))<=v*el && w*t::dist(f*y,n*(k*r))<=w*er && u*t::dist(p*l,p*r)<=u*packet)
        by(nonlinear_arith) requires t::dist(f*x,m*(k*l))<=el,t::dist(f*y,n*(k*r))<=er,t::dist(p*l,p*r)<=packet;
    assert(v*(f*x)==aa && v*(m*(k*l))==lc && w*(f*y)==bb && w*(n*(k*r))==rc)
        by(nonlinear_arith) requires aa==p*f*(x*n),bb==p*f*(y*m),lc==m*n*k*(p*l),rc==m*n*k*(p*r),v==n*p,w==m*p;
}
pub proof fn two<P:noise::Primitives,S,Q,T,J,R>(a:Population,b:Population,l:arm::Arm<S,Q,R>,r:arm::Arm<T,J,R>,
    g:nested::Program,e:transfer::Experiment<R>,x:nat,m:nat,y:nat,n:nat)
    requires nested::legal(g),g.mac==crate::second_mix::mac::<P>(),!l.start.arm,r.start.arm,
        arm::certified::<P,S,Q,R>(a,b,l,e,x,m),arm::certified::<P,T,J,R>(a,b,r,e,y,n),
    ensures units(a,b)*t::dist(x*n,y*m)<=charge::<P,S,Q,T,J,R>(a,b,l,r,g,e,m,n),
{
    hide(keys::copies);hide(law::ideal_scale);hide(arm::base);hide(pkt::real_scale);hide(arm::price);
    hide(keys::generic);hide(nested::price);hide(transfer::observer);hide(nested::sample);
    let d=law::ideal_scale();let base=arm::base(a,b);let s=pkt::real_scale();let rep=keys::copies(a)*keys::copies(b);
    let o=transfer::observer(e);let vl=keys::generic(nested::sample(g,o,false,false));let vr=keys::generic(nested::sample(g,o,true,true));
    arm::one::<P,S,Q,R>(a,b,l,g,e,false,x,m);arm::one::<P,T,J,R>(a,b,r,g,e,true,y,n);
    nested::two_sessions(g,o);
    assert(nested::total(g,o,false,false)==s*vl && nested::total(g,o,true,true)==s*vr) by {reveal(keys::generic);}
    let pl=arm::price::<P,S,Q,R>(a,b,l,g,e,false,m);let pr=arm::price::<P,T,J,R>(a,b,r,g,e,true,n);
    let pk=nested::price(g,o,true)+nested::price(g,o,false);
    algebra(d*base,d*rep,s,x,y,m,n,vl,vr,pl,pr,pk);
    assert(s*(d*base)==units(a,b) && m*n*(d*rep)*pk==m*n*d*rep*pk) by(nonlinear_arith)
        requires units(a,b)==s*d*base;
}
}
