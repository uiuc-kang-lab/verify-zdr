//! Lift certified stopped source rows to one common nested packet reader.
use vstd::prelude::*;
use crate::{application::{nested,transfer as view},probability::Population,key_law as law,key_law::tickets as bank,
    key_projection as keys,source_mass as src,shared_issuer as h,traffic as t,noise};
verus! {
pub type Render<S,R>=spec_fn(law::Outcome<S>,Option<law::Outcome<S>>)->view::View<R>;
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(R)]
pub struct Arm<S,Q,R>{pub start:h::Pair<S,Q>,pub render:Render<S,R>,pub known:src::Table,pub other:nat}
pub open spec fn vote<S,Q,R>(a:Arm<S,Q,R>,e:view::Experiment<R>)->h::Judge<S> {
    |x:law::Outcome<S>,y:Option<law::Outcome<S>>|(e.test)((a.render)(x,y))
}
pub open spec fn stopped<P:noise::Primitives,S,Q,R>(a:Population,b:Population,arm:Arm<S,Q,R>,i:nat,j:nat,original:bool)->view::View<R> {
    let p=arm.start;let out=h::get::<P,S,Q>(a,p,i,original);let prior=h::prefix::<P,S,Q>(p,out);
    let next=if (p.launch)(prior){Some(bank::run::<P,S>(b,h::inner::<P,S,Q>(p,out),j,original))}else{None};
    (arm.render)(out,next)
}
pub open spec fn lost<P:noise::Primitives,S,Q,R>(a:Population,b:Population,arm:Arm<S,Q,R>,g:nested::Program,
    e:view::Experiment<R>,bit:bool)->src::Table {
    |i:nat,j:nat|{
        let (x,y)=nested::packets(g,bit,bit,nested::key(g,keys::id(a,i)),nested::key(g,keys::id(b,j)));
        t::vote(view::mismatch(stopped::<P,S,Q,R>(a,b,arm,i,j,false),view::model(e,x,y)).is_some())
    }
}
pub open spec fn base(a:Population,b:Population)->nat {src::total(a,b,src::mass(a,b))}
pub open spec fn certified<P:noise::Primitives,S,Q,R>(a:Population,b:Population,arm:Arm<S,Q,R>,e:view::Experiment<R>,x:nat,m:nat)->bool {
    let p=arm.start;let known=arm.known;let full=src::copies(src::mass(a,b),m);
    &&& h::admitted::<P,S,Q>(a,b,p)
    &&& forall|i:nat,j:nat|i<bank::size(a) && j<bank::size(b) ==> #[trigger] known(i,j)<=full(i,j)
    &&& src::total(a,b,known)+arm.other<=src::total(a,b,full)
    &&& base(a,b)*x==src::accepted(a,b,known,h::score::<P,S,Q>(a,b,p,vote(arm,e),true,true))+arm.other
}
pub open spec fn price<P:noise::Primitives,S,Q,R>(a:Population,b:Population,arm:Arm<S,Q,R>,g:nested::Program,
    e:view::Experiment<R>,bit:bool,m:nat)->nat {
    let d=law::ideal_scale();let full=src::total(a,b,src::copies(src::mass(a,b),m));let common=src::total(a,b,arm.known);
    d*((full-common) as nat)+m*h::fee::<P,S,Q>(a,b,arm.start,vote(arm,e))+
        m*d*h::double(a,b,lost::<P,S,Q,R>(a,b,arm,g,e,bit))
}
pub proof fn exterior<P:noise::Primitives,S,Q,R>(a:Population,b:Population,arm:Arm<S,Q,R>,g:nested::Program,e:view::Experiment<R>,bit:bool)
    requires a.samples>0,b.samples>0,
    ensures ({
        let z=nested::sample(g,view::observer(e),bit,bit);let cost=h::double(a,b,lost::<P,S,Q,R>(a,b,arm,g,e,bit));
        &&& t::dist(h::total::<P,S,Q>(a,b,arm.start,vote(arm,e),false,false),keys::copies(a)*keys::copies(b)*keys::generic(z))<=cost
    }),
{
    hide(h::get);hide(bank::run);hide(stopped);hide(view::model);hide(view::mismatch);hide(nested::packets);
    hide(crate::application::ballot);hide(view::observer);hide(keys::id);hide(keys::copies);
    let z=nested::sample(g,view::observer(e),bit,bit);
    let orig=h::score::<P,S,Q>(a,b,arm.start,vote(arm,e),false,false);let end=|i:nat,j:nat|z(keys::id(a,i),keys::id(b,j));
    let diff=lost::<P,S,Q,R>(a,b,arm,g,e,bit);
    let l=|i:nat|bank::sum(b,|j:nat|orig(i,j));let r=|i:nat|bank::sum(b,|j:nat|end(i,j));let cost=|i:nat|bank::sum(b,|j:nat|diff(i,j));
    assert forall|i:nat|i<bank::size(a) implies t::dist(l(i),r(i))<=#[trigger] cost(i) by {
        assert forall|j:nat|j<bank::size(b) implies t::dist(orig(i,j),end(i,j))<=#[trigger] diff(i,j) by {
            let (x,y)=nested::packets(g,bit,bit,nested::key(g,keys::id(a,i)),nested::key(g,keys::id(b,j)));
            let v=stopped::<P,S,Q,R>(a,b,arm,i,j,false);view::view_vote(e,v,x,y);
            assert(orig(i,j)==t::vote((e.test)(v))) by {reveal(stopped);}
        }
        h::weighted(b,|j:nat|orig(i,j),|j:nat|end(i,j),|j:nat|diff(i,j),1);
    }
    h::weighted(a,l,r,cost,1);keys::two(a,b,z);
}
pub proof fn one<P:noise::Primitives,S,Q,R>(a:Population,b:Population,arm:Arm<S,Q,R>,g:nested::Program,e:view::Experiment<R>,bit:bool,x:nat,m:nat)
    requires certified::<P,S,Q,R>(a,b,arm,e,x,m),
    ensures ({
        let d=law::ideal_scale();let k=keys::copies(a)*keys::copies(b);
        let ideal=keys::generic(nested::sample(g,view::observer(e),bit,bit));
        &&& t::dist(d*base(a,b)*x,m*(d*k*ideal))<=price::<P,S,Q,R>(a,b,arm,g,e,bit,m)
    }),
{
    hide(law::ideal_scale);hide(lost);hide(h::double);hide(h::fee);hide(h::total);hide(src::total);hide(keys::copies);hide(keys::generic);
    let d=law::ideal_scale();let k=keys::copies(a)*keys::copies(b);let base=base(a,b);
    let mid=h::total::<P,S,Q>(a,b,arm.start,vote(arm,e),false,false);
    let ideal=keys::generic(nested::sample(g,view::observer(e),bit,bit));
    let physical=base*x;let lower=src::total(a,b,arm.known);let upper=src::total(a,b,src::copies(src::mass(a,b),m));
    let fee=h::fee::<P,S,Q>(a,b,arm.start,vote(arm,e));
    let inn=h::double(a,b,lost::<P,S,Q,R>(a,b,arm,g,e,bit));
    src::source::<P,S,Q>(a,b,arm.start,vote(arm,e),arm.known,arm.other,m);
    exterior::<P,S,Q,R>(a,b,arm,g,e,bit);
    crate::continuation::scaled(mid,k*ideal,m*d);
    assert(m*d*t::dist(mid,k*ideal)<=m*d*inn) by(nonlinear_arith) requires t::dist(mid,k*ideal)<=inn;
    assert(d*physical==d*base*x && m*(d*mid)==m*d*mid && m*(d*k*ideal)==m*d*(k*ideal)) by(nonlinear_arith) requires physical==base*x;
}
}
