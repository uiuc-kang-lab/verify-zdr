// This module is checked in the original model/workload crate. All values
// crossing from the returned-header crate are pure prefix/Word options.
use vstd::prelude::*;
use confined_boundary::{composition::Handler,effects::Hash,noise_nk::Primitives,nitro_client::Initiator};
use confined_producer::Producer;
use crate::{bridge::{self as b,Bank,Packets,Cells,Projection},portable::{self,Observation,Family},
    marginal::{self,balances,projected},joint::finite_oracle::{Law,expectation,weight}};

verus! {
pub type Link=(int,int);
pub open spec fn score<V>(x:Observation<V>,f:Family<V>,missing:bool)->nat{
    if x.1.is_some(){if (f.2)(x.0,x.1.unwrap()){1}else{0}}else if missing{1}else{0}
}
pub open spec fn uncovered<V,P:Primitives,N:Initiator,H:Handler>(
    y:Bank<V,P,N,H>,x:Observation<V>,f:Family<V>)->nat{
    if x.0==y.prefix && x.1==Some(portable::encode(y.history(portable::observer(f)))){0}else{1}
}
pub open spec fn link_ok<V,P:Primitives,N:Initiator,H:Handler>(
    links:Law<Link>,ys:Law<Bank<V,P,N,H>>,xs:Law<Observation<V>>,m:nat,n:nat)->bool{
    &&& balances(links,|k:Link|k.0,ys,m) && balances(links,|k:Link|k.1,xs,n)
    &&& forall|i:int|0<=i<links.len() && (#[trigger] links[i]).1>0 ==> {
        let k=links[i].0;0<=k.0<ys.len() && 0<=k.1<xs.len()
    }
}
pub proof fn calibrate<V,P:Primitives,N:Initiator,H:Handler>(
    links:Law<Link>,ys:Law<Bank<V,P,N,H>>,xs:Law<Observation<V>>,m:nat,n:nat,f:Family<V>,missing:bool)
    requires link_ok(links,ys,xs,m,n),
    ensures ({
        let a=expectation(ys,|y:Bank<V,P,N,H>|y.vote(portable::observer(f)));
        let z=expectation(xs,|x:Observation<V>|score(x,f,missing));
        let bad=expectation(links,|p:Link|uncovered(ys[p.0].0,xs[p.1].0,f));
        &&& m*a<=n*z+bad && n*z<=m*a+bad
    }),
{
    let v=|y:Bank<V,P,N,H>|y.vote(portable::observer(f));
    let raw=|x:Observation<V>|score(x,f,missing);
    let a=|k:Link|v(ys[k.0].0);let z=|k:Link|raw(xs[k.1].0);
    let bad=|k:Link|uncovered(ys[k.0].0,xs[k.1].0,f);
    assert forall|i:int|0<=i<links.len() && (#[trigger] links[i]).1>0 implies ({
        let k=links[i].0;a(k)<=z(k)+bad(k) && z(k)<=a(k)+bad(k)
    }) by {
        let k=links[i].0;let y=ys[k.0].0;
        portable::outer(y,f);
    }
    marginal::differences(links,a,z,bad);
    projected(links,|k:Link|k.0,ys,m,v,a);
    projected(links,|k:Link|k.1,xs,n,raw,z);
}
pub proof fn application<'a,S,V,I,R,C,T,P:Primitives,N:Initiator,D:Hash,F:FnMut()->bool>(
    a:Projection<S,V,I,R,C,T>,ys:Law<Bank<V,P,N,Producer<'a,F>>>,pack:Packets,
    cells:Cells<P,N,Producer<'a,F>>,s:nat,m:nat,device:nat,base:nat,
    links:Law<Link>,xs:Law<Observation<V>>,n:nat,f:Family<V>)
    requires a.observer==portable::observer(f),s>0,m>0,n>0,link_ok(links,ys,xs,m,n),
        balances(cells,|c|b::source(c),a.tickets(),s),balances(cells,|c|b::target(c),ys,m),
        balances(cells,|c|b::matched(c),a.opened(),s),balances(cells,|c|b::packet(c),pack,s),
        forall|i:int|0<=i<cells.len() && (#[trigger] cells[i]).1>0 ==> b::covered(a,ys,pack,cells[i].0),
        device<=a.votes()+base,a.votes()<=device+base,
    ensures ({
        let min=expectation(xs,|x:Observation<V>|score(x,f,false));let max=expectation(xs,|x:Observation<V>|score(x,f,true));
        let u=expectation(cells,|c|b::loss::<V,P,N,D,F>(a.observer,ys,pack,c));
        let mismatch=expectation(links,|p:Link|uncovered(ys[p.0].0,xs[p.1].0,f));
        &&& s*device<=n*min+s*base+u+mismatch && n*max<=s*device+s*base+u+mismatch
    }),
{
    b::adjacent::<S,V,I,R,C,T,P,N,D,F>(a,ys,pack,cells,s,m,device,base);
    calibrate(links,ys,xs,m,n,f,false);
    calibrate(links,ys,xs,m,n,f,true);
    let old=|y:Bank<V,P,N,Producer<'a,F>>|y.vote(a.observer);
    let cmp=|y:Bank<V,P,N,Producer<'a,F>>|y.vote(portable::observer(f));
    assert(old =~= cmp);
}

pub proof fn complete<'a,S,V,I,A,B,R,C,T,P:Primitives,N:Initiator,D:Hash,F:FnMut()->bool>(
    dev:Projection<S,V,I,A,B,T>,a:Projection<S,V,I,R,C,T>,ys:Law<Bank<V,P,N,Producer<'a,F>>>,
    pack:Packets,cells:Cells<P,N,Producer<'a,F>>,s:nat,m:nat,epsilon:nat,lc:nat,rc:nat,arms:nat,
    links:Law<Link>,xs:Law<Observation<V>>,n:nat,f:Family<V>)
    requires dev.prefix==a.prefix,dev.observer==a.observer,dev.show==a.show,dev.horizon==a.horizon,
        a.observer==portable::observer(f),s>0,m>0,n>0,link_ok(links,ys,xs,m,n),({
            let w=a.prefix.total()*crate::joint::finite_oracle::power(2,a.horizon.bits());
            let cost=b::cost(a,epsilon,lc,rc,arms);
            &&& weight(crate::app::experiment(a.prefix,a.own,a.machine,a.sample,a.observer.viewer(a.show),a.horizon))==w
            &&& weight(crate::app::experiment(dev.prefix,dev.own,dev.machine,dev.sample,dev.observer.viewer(dev.show),dev.horizon))==w
            &&& a.votes()<=dev.votes()+cost && dev.votes()<=a.votes()+cost
        }),
        balances(cells,|c|b::source(c),a.tickets(),s),balances(cells,|c|b::target(c),ys,m),
        balances(cells,|c|b::matched(c),a.opened(),s),balances(cells,|c|b::packet(c),pack,s),
        forall|i:int|0<=i<cells.len() && (#[trigger] cells[i]).1>0 ==> b::covered(a,ys,pack,cells[i].0),
    ensures ({
        let denominator=s*a.prefix.total()*crate::joint::finite_oracle::power(2,a.horizon.bits());
        let min=expectation(xs,|x:Observation<V>|score(x,f,false));
        let max=expectation(xs,|x:Observation<V>|score(x,f,true));
        let u=expectation(cells,|c|b::loss::<V,P,N,D,F>(a.observer,ys,pack,c));
        let mismatched=expectation(links,|k:Link|uncovered(ys[k.0].0,xs[k.1].0,f));
        let cap=crate::app::least(denominator,s*b::cost(a,epsilon,lc,rc,arms)+u)+mismatched;
        &&& denominator==weight(links) && denominator==n*weight(xs) && denominator==weight(cells)
        &&& s*dev.votes()<=n*min+cap && n*max<=s*dev.votes()+cap
    }),
{
    b::application::<S,V,I,A,B,R,C,T,P,N,D,F>(dev,a,ys,pack,cells,s,m,epsilon,lc,rc,arms);
    calibrate(links,ys,xs,m,n,f,false);
    calibrate(links,ys,xs,m,n,f,true);
    let ys_vote=|y:Bank<V,P,N,Producer<'a,F>>|y.vote(a.observer);
    assert(ys_vote =~= |y:Bank<V,P,N,Producer<'a,F>>| y.vote(portable::observer(f)));
    let one=|_:Link|1nat;
    let yc=|_:Bank<V,P,N,Producer<'a,F>>|1nat;
    let xc=|_:Observation<V>|1nat;
    projected(links,|k:Link|k.0,ys,m,yc,one);
    projected(links,|k:Link|k.1,xs,n,xc,one);
    crate::joint::finite_oracle::constant(links,one,1);
    crate::joint::finite_oracle::constant(ys,yc,1);
    crate::joint::finite_oracle::constant(xs,xc,1);
    let p=a.prefix.total();let q=crate::joint::finite_oracle::power(2,a.horizon.bits());
    assert(s*p*q==s*(p*q)) by(nonlinear_arith);
}
}
