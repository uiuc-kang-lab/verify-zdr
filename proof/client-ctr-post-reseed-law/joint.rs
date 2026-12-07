// Same physical reseed key and IV enter the keyed source interpreter, including reuse.
use vstd::prelude::*;
use crate::{coupling::{self,Entry,State},expose::*,fibers,law::power,mass,permutation::{self,Perm},
    sampling,sharp,support::{self,b,total},transfer};
verus! {
pub struct Experiment {
    pub s:Partial,pub x:nat,pub m:fibers::Masks,pub expansion_key:nat,pub labels:Seq<nat>,
    pub prior:Map<nat,Entry>,pub n:nat,pub rs:Seq<nat>,pub future:spec_fn(nat)->Perm,pub event:sampling::Event,
}
pub open spec fn valid(e:Experiment)->bool {
    good(e.s) && d(e.s)>=3 && e.x<b() && e.expansion_key<b()*b() &&
    fibers::allowed(e.labels) && e.labels.contains(e.expansion_key) && !e.prior.contains_key(e.expansion_key) &&
    coupling::sound_db(e.prior) && (forall|k:nat| #[trigger] e.prior.contains_key(k) ==> e.labels.contains(k)) &&
    0<e.n<=100 && e.rs.len()==e.n &&
    (forall|i:int| 0<=i<e.n ==> #[trigger] e.rs[i]<permutation::tails()) &&
    (forall|i:nat| permutation::fixes_tail(#[trigger] (e.future)(i)))
}
pub open spec fn three(e:Experiment,t:nat,r:nat)->Chain {
    let j=fibers::jcount(e.s);chain(e.s,e.x,t/j,t%j,r)
}
pub open spec fn install(e:Experiment,t:nat,r:nat,f:Perm)->State {
    let c=three(e,t,r);let db=e.prior.insert(e.expansion_key,Entry{origin:(b()-1) as nat,p:f});
    coupling::seed(fibers::key(e.m,c.y,c.z),fibers::iv(e.m,c.w),db)
}
pub open spec fn actual(e:Experiment,t:nat,r:nat,f:Perm)->nat {
    let s=install(e,t,r,f);
    transfer::integral(e.n,|zs:Seq<nat>|mass::count(e.n,transfer::row(s,zs,e.rs,e.future,transfer::run_all(),e.event)))
}
pub open spec fn full(e:Experiment)->nat {power(total(),e.n)*mass::vol(e.n)}
pub open spec fn target(e:Experiment)->nat {sampling::mass(e.n,0,e.event)*mass::vol(e.n)}
pub open spec fn small(e:Experiment)->nat {
    support::over()*power(total(),(e.n-1) as nat)*mass::vol(e.n)*mass::budget(e.n,e.labels.len()+1)
}
pub open spec fn large(e:Experiment)->nat {full(e)*permutation::choices()}
pub proof fn bounded_mass(e:Experiment,s:State)
    ensures ({let a:transfer::Weight=|zs:Seq<nat>|mass::count(e.n,transfer::row(s,zs,e.rs,e.future,transfer::run_all(),e.event));
             transfer::integral(e.n,a)<=full(e) && target(e)<=full(e)})
{
    let a:transfer::Weight=|zs:Seq<nat>|mass::count(e.n,transfer::row(s,zs,e.rs,e.future,transfer::run_all(),e.event));
    assert forall|zs:Seq<nat>| zs.len()==e.n && mass::outputs(zs) implies #[trigger] a(zs)<=mass::vol(e.n) by {
        mass::capacity(e.n,transfer::row(s,zs,e.rs,e.future,transfer::run_all(),e.event));
    }
    transfer::mixture(e.n,a,a,1,0,mass::vol(e.n));
    let o=crate::history::Outcome::Waiting(0);
    let c:transfer::Weight=|zs:Seq<nat>|sampling::hit(e.event,coupling::reference(o,0,zs,transfer::run_all()));
    assert forall|zs:Seq<nat>| zs.len()==e.n && mass::outputs(zs) implies #[trigger] c(zs)<=1 by {}
    transfer::mixture(e.n,c,c,1,0,1);transfer::reference_mass(e.n,o,0,e.event,c);
    assert(sampling::mass(e.n,0,e.event)*mass::vol(e.n)<=power(total(),e.n)*mass::vol(e.n)) by(nonlinear_arith)
        requires sampling::mass(e.n,0,e.event)<=power(total(),e.n);
}
pub proof fn physical(e:Experiment,t:nat,r:nat,f:Perm)
    requires valid(e),t<fibers::span(e.s),r<d(e.s)-2,extends(three(e,t,r).table,f),
    ensures ({let c=three(e,t,r);let s=install(e,t,r,f);
        extends(e.s,f) && c.y==(f.f)(e.x) && c.z==(f.f)(c.y) && c.w==(f.f)(c.z) &&
        s.k==fibers::key(e.m,c.y,c.z) && s.v==fibers::iv(e.m,c.w) &&
        (forall|x:nat| x<b() ==> #[trigger] coupling::get(s.db[e.expansion_key],x,0)==(f.f)(support::ctr(x,1)))})
{
    let l=fibers::jcount(e.s);
    assert(t/l<d(e.s) && t%l<l) by(nonlinear_arith) requires 0<l,t<d(e.s)*l;
    real_chain(e.s,e.x,t/l,t%l,r,f);
    assert forall|x:nat| x<b() implies #[trigger] coupling::get(install(e,t,r,f).db[e.expansion_key],x,0)==(f.f)(support::ctr(x,1)) by {
        let y=support::ctr(x,1);permutation::rebased((b()-1) as nat,y);
        assert(support::ctr((b()-1) as nat,y+1)==y);
    }
}
#[verifier::nonlinear]
pub proof fn one(e:Experiment,t:nat,r:nat,f:Perm)
    requires valid(e),t<fibers::span(e.s),r<d(e.s)-2,extends(three(e,t,r).table,f),
    ensures ({let h=permutation::choices();let z=install(e,t,r,f).k;
        let err=if e.labels.contains(z){large(e)}else{small(e)};
        actual(e,t,r,f)*h<=target(e)*h+err && target(e)*h<=actual(e,t,r,f)*h+err})
{
    physical(e,t,r,f);let s=install(e,t,r,f);let l=fibers::jcount(e.s);
    real_chain(e.s,e.x,t/l,t%l,r,f);let c=three(e,t,r);
    if e.labels.contains(s.k) {bounded_mass(e,s);}
    else {
        let u=e.labels.push(s.k);assert(u[e.labels.len() as int]==s.k);
        assert forall|k:nat| #[trigger] s.db.contains_key(k) implies u.contains(k) by {
            if k!=e.expansion_key {assert(e.prior.contains_key(k));}
            assert(e.labels.contains(k));let i=choose|i:int| 0<=i<e.labels.len() && e.labels[i]==k;assert(u[i]==k);
        }
        assert forall|k:nat| #[trigger] s.db.contains_key(k) implies coupling::sound(s.db[k]) by {
            if k!=e.expansion_key {assert(e.prior.contains_key(k));}
        }
        fibers::decode_key(e.m,c.y,c.z,0);
        sharp::retained_error(e.n,s.k,s.v,s.db,e.labels,e.rs,e.future,e.event);
    }
}
pub open spec fn sum(e:Experiment,k:nat,r:nat,world:spec_fn(nat)->Perm)->nat decreases k {
    if k==0 {0} else {let j=(k-1) as nat;sum(e,j,r,world)+actual(e,j,r,world(j))}
}
pub open spec fn budget(e:Experiment,k:nat)->nat {
    let c=fibers::bad(e.s,e.x,e.m,e.labels,k);((k-c) as nat)*small(e)+c*large(e)
}
#[verifier::nonlinear]
proof fn add_bound(w:nat,t:nat,h:nat,a:nat,k:nat,bad:nat,small:nat,big:nat,hit:bool)
    requires bad<=k,
        w*h<=k*t*h+(k-bad)*small+bad*big && k*t*h<=w*h+(k-bad)*small+bad*big,
        a*h<=t*h+(if hit {big}else{small}) && t*h<=a*h+(if hit {big}else{small}),
    ensures ({let n=if hit{bad+1}else{bad};(w+a)*h<=(k+1)*t*h+(k+1-n)*small+n*big &&
        (k+1)*t*h<=(w+a)*h+(k+1-n)*small+n*big})
{}
pub proof fn post_reseed(e:Experiment,k:nat,r:nat,world:spec_fn(nat)->Perm)
    requires valid(e),k<=fibers::span(e.s),r<d(e.s)-2,
        forall|t:nat| t<k ==> extends(three(e,t,r).table,#[trigger] world(t)),
    ensures ({let h=permutation::choices();sum(e,k,r,world)*h<=k*target(e)*h+budget(e,k) &&
        k*target(e)*h<=sum(e,k,r,world)*h+budget(e,k)}),decreases k
{
    if k==0 {fibers::bad_zero(e.s,e.x,e.m,e.labels);}
    else {let j=(k-1) as nat;post_reseed(e,j,r,world);
        let s=install(e,j,r,world(j));one(e,j,r,world(j));
        fibers::base_case(e.s,e.x,e.m,e.labels,j);fibers::bad_increment(e.s,e.x,e.m,e.labels,j);
        let l=fibers::jcount(e.s);assert(s.k==fibers::at(e.s,e.x,j/l,j%l,e.m));
        let c=fibers::bad(e.s,e.x,e.m,e.labels,j);let hit=e.labels.contains(s.k);
        assert(budget(e,j)==((j-c) as nat)*small(e)+c*large(e));
        if hit {assert(budget(e,k)==((j-c) as nat)*small(e)+(c+1)*large(e));}
        else {assert(budget(e,k)==((j+1-c) as nat)*small(e)+c*large(e));}
        add_bound(sum(e,j,r,world),target(e),permutation::choices(),actual(e,j,r,world(j)),j,c,small(e),large(e),hit);
    }
}
} // verus!
