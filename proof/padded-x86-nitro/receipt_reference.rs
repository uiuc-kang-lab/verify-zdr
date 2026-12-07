//! Construct both model receipt laws by integrating the application's own runs.
use vstd::prelude::*;
use roster::{noise,support,traffic,two,workers as w};
use crate::{device_rows as dev,exposure as x,history_laws as q,hybrid as h,normalized,
            overlap as z,prices,receipt_laws as rc,timed_issuer as t};
use rc::{Atom,Cuts,Rows,Trial};

verus! {

pub open spec fn weight_at<T>(s:dev::Sources,world:x::Fibers<Atom<T>>,bit:bool,k:Atom<T>)->nat {
    x::exterior(s,world,bit,|u:Atom<T>|u==k)
}
pub open spec fn model_column<T>(s:dev::Sources,world:x::Fibers<Atom<T>>,bit:bool,scale:nat)->q::Mass<Atom<T>> {
    |k:Atom<T>|scale*weight_at(s,world,bit,k)
}
// Each model row is the stopped history of one invocation of the specified driver.
pub open spec fn inside<T>(world:x::Fibers<Atom<T>>,cuts:Cuts<T>,keys:Seq<Atom<T>>,bit:bool)->bool {
    forall|u:w::Rows| {
        let xs=#[trigger] world(u);
        let key=if bit{xs[0].seen.left}else{xs[0].seen.right};
        xs.len()==1 && keys.contains(key) && rc::feasible(cuts(key.0),key.1)
    }
}
pub proof fn column<T>(s:dev::Sources,world:x::Fibers<Atom<T>>,bit:bool,scale:nat,keys:Seq<Atom<T>>,cuts:Cuts<T>)
    requires keys.no_duplicates(),inside(world,cuts,keys,bit),x::joint_mass(s,world)>0,
    ensures ({
        let j=x::joint_mass(s,world);let m=model_column(s,world,bit,scale);let bins=q::bins(keys,m);
        &&& x::marginal(s,world,bit,bins,j,scale*j)
        &&& q::votes(keys,m,|_:Atom<T>|true)==scale*j
        &&& forall|k:Atom<T>| !rc::feasible(cuts(k.0),k.1) ==> #[trigger] m(k)==0
    }),
{
    let j=x::joint_mass(s,world);let m=model_column(s,world,bit,scale);let bins=q::bins(keys,m);
    assert forall|i:int,k:int| 0<=i<k<bins.len() implies
        #[trigger] bins[i].observation!=#[trigger] bins[k].observation by {assert(keys[i]!=keys[k]);}
    assert forall|i:int| 0<=i<bins.len() implies
        j*(#[trigger] bins[i]).mass==(scale*j)*x::exterior(s,world,bit,|k:Atom<T>|k==bins[i].observation) by {
        let obj=keys[i];
        assert((|k:Atom<T>|k==obj) =~= (|k:Atom<T>|k==bins[i].observation));
        let w=weight_at(s,world,bit,obj);
        assert(j*(scale*w)==(scale*j)*w) by(nonlinear_arith);
    }
    let yes=|_:Atom<T>|true;
    x::prefix_tally(s,world,bit,bins,j,scale*j,yes);
    let seen=|k:Atom<T>|x::contains_observation(bins,k) && yes(k);
    let selected=|u:w::Rows|x::count(world(u),seen,bit);
    let full=|u:w::Rows|x::weight(world(u));
    assert forall|u:w::Rows| #[trigger] selected(u)==full(u) by {
        let xs=world(u);let k=if bit{xs[0].seen.left}else{xs[0].seen.right};
        let i=choose|i:int| 0<=i<keys.len() && keys[i]==k;
        assert(bins[i].observation==k);
        assert(seen(k));assert(xs.last()==xs[0]);
        reveal_with_fuel(x::count,2);reveal_with_fuel(x::weight,2);
    }
    assert(selected =~= full);
    assert(q::votes(keys,m,yes)==scale*j) by(nonlinear_arith)
        requires j>0,j*q::votes(keys,m,yes)==(scale*j)*j;
    assert forall|k:Atom<T>| !rc::feasible(cuts(k.0),k.1) implies #[trigger] m(k)==0 by {
        let hit=|v:Atom<T>|v==k;
        let count=|u:w::Rows|x::count(world(u),hit,bit);let zero=|_:w::Rows|0nat;
        assert forall|u:w::Rows| #[trigger] count(u)==0 by {
            let xs=world(u);let v=if bit{xs[0].seen.left}else{xs[0].seen.right};
            assert(v!=k);assert(xs.last()==xs[0]);reveal_with_fuel(x::count,2);
        }
        assert(count =~= zero);
        x::physical_affine(s,zero,zero,zero,1);
        assert(weight_at(s,world,bit,k)==0);
    }
}

pub open spec fn columns<T>(s:dev::Sources,world:x::Fibers<Atom<T>>,cuts:Cuts<T>,actual_trials:Seq<Trial<T>>,ideal:Seq<Trial<T>>)->rc::Fine<T> {
    let a=rc::total(actual_trials);let b=rc::total(ideal);let j=x::joint_mass(s,world);
    q::Laws{real:rc::scaled(actual_trials,cuts,b*j),ideal:rc::scaled(ideal,cuts,a*j),
            model_real:model_column(s,world,true,a*b),model_ideal:model_column(s,world,false,a*b)}
}
pub proof fn application<P:noise::Primitives,A,S,T>(s:dev::Sources,a:A,p:z::Policy<S>,l:z::Tape<S>,r:z::Tape<S>,
    start:z::Joint<S>,n:nat,d:nat,caps:Seq<nat>,proj:x::Projection<S,Atom<T>>,f:spec_fn(Atom<T>)->bool,
    vs:Seq<T>,actual_trials:Seq<Trial<T>>,ideal:Seq<Trial<T>>,cuts:Cuts<T>,rows:Rows<T>)
    requires start.issuer.rows.len()==start.issuer.grants.len(),d>0,two::scale()>0,
        forall|v:S| t::supported(#[trigger] l(v)), forall|v:S| t::supported(#[trigger] r(v)),
        forall|v:S,j:t::TimedHistory| (p.vote)(v,j)==f(#[trigger] proj(v,j)),
        h::valid::<P,_>(dev::roster(s),seq![],z::driver(a,true,p,r),start,n),
        normalized::priced::<P,_>(dev::roster(s),seq![],z::driver(a,true,p,r),start,n,d,caps),
        rc::total(actual_trials)>0,rc::total(ideal)>0,
        ({
            let keys=rc::bins(vs,rows);let world=q::reference::<P,_,_,_>(s,a,p,l,r,start,n,proj);
            &&& keys.no_duplicates() && rc::covered(actual_trials,cuts,keys) && rc::covered(ideal,cuts,keys)
            &&& x::joint_mass(s,world)>0 && inside(world,cuts,keys,true) && inside(world,cuts,keys,false)
        }),
    ensures ({
        let world=q::reference::<P,_,_,_>(s,a,p,l,r,start,n,proj);let j=x::joint_mass(s,world);
        let laws=columns(s,world,cuts,actual_trials,ideal);let keys=rc::bins(vs,rows);
        let mass=rc::total(actual_trials)*rc::total(ideal)*j;
        let risk=dev::integrate(s,|u:w::Rows|z::risk(a,p,h::channels::<P>(dev::roster(s),u,true)+seq![],start,n,l,r));
        let price=dev::factor(s)*(support::mass(h::laws(dev::roster(s)))*prices::total(caps));
        d*j*traffic::dist(q::votes(keys,laws.real,f),q::votes(keys,laws.ideal,f))<=
            d*j*rc::cost(vs,laws,cuts,rows,f)+mass*(d*risk+price)
    }),
{
    let world=q::reference::<P,_,_,_>(s,a,p,l,r,start,n,proj);let j=x::joint_mass(s,world);
    let a0=rc::total(actual_trials);let b0=rc::total(ideal);let mass=a0*b0*j;
    let keys=rc::bins(vs,rows);let laws=columns(s,world,cuts,actual_trials,ideal);let yes=|_:Atom<T>|true;
    column(s,world,true,a0*b0,keys,cuts);column(s,world,false,a0*b0,keys,cuts);
    rc::normalized_population(actual_trials,cuts,keys,b0*j);rc::normalized_population(ideal,cuts,keys,a0*j);
    assert(mass>0 && b0*j*a0==mass && a0*j*b0==mass) by(nonlinear_arith) requires a0>0,b0>0,j>0,mass==a0*b0*j;
    assert forall|i:int| 0<=i<vs.len() implies rc::supported(#[trigger] vs[i],cuts(vs[i]),rows(vs[i]),laws) by {
        let v=vs[i];let rs=rows(v);
        assert forall|h:int| 0<=h<rs.len() && !rc::feasible(cuts(v),#[trigger] rs[h]) implies ({
            let k=(v,rs[h]);(laws.real)(k)+(laws.ideal)(k)+(laws.model_real)(k)+(laws.model_ideal)(k)==0
        }) by {
            let k=(v,rs[h]);
            rc::absent(actual_trials,cuts,keys,k);rc::absent(ideal,cuts,keys,k);
        }
    }
    rc::interval(vs,laws,cuts,rows,f);
    assert(q::delta(keys,laws,yes)==0);
    q::release_with_residual::<P,_,_,_>(s,a,p,l,r,start,n,d,caps,proj,f,keys,laws,mass,rc::cost(vs,laws,cuts,rows,f));
}
}
