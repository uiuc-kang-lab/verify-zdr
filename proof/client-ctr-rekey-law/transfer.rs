// Combine the keyed execution, stopped source outcome and finite counting measure.
use vstd::prelude::*;
use crate::{coupling::*,mass::*,permutation::*,support::{self,b,total},sampling,history::Outcome,law::power};
verus! {
pub open spec fn tape(zs:Seq<nat>,qs:Seq<nat>,rs:Seq<nat>)->Seq<Ticket> {
    Seq::new(zs.len(),|i:int|Ticket{z:zs[i],q:qs[i],r:rs[i]})
}
pub open spec fn row(s:State,zs:Seq<nat>,rs:Seq<nat>,p:spec_fn(nat)->Perm,go:Policy,e:sampling::Event)->Test {
    |qs:Seq<nat>|sampling::hit(e,crate::coupling::real(s,tape(zs,qs,rs),p,go))==1
}
pub open spec fn setup(s:State,u:Seq<nat>,rs:Seq<nat>,n:nat,p:spec_fn(nat)->Perm)->bool {
    s.k<b()*b() && s.v<b() && !s.db.contains_key(s.k) && u.contains(s.k) &&
    (forall|k:nat| #[trigger] s.db.contains_key(k) ==> u.contains(k)) &&
    (forall|i:nat| fixes_tail(#[trigger] p(i))) && rs.len()==n &&
    (forall|i:int| 0<=i<n ==> #[trigger] rs[i]<tails())
}
#[verifier::nonlinear]
proof fn deviation(c:nat,neg:nat,w:nat,h:nat,m:nat,ideal:nat)
    requires c+neg==w,ideal<=1,(if ideal==1 {neg} else {c})*h<=w*m,
    ensures c*h<=ideal*w*h+w*m && ideal*w*h<=c*h+w*m
{}
pub proof fn exact_row(s:State,u:Seq<nat>,zs:Seq<nat>,rs:Seq<nat>,p:spec_fn(nat)->Perm,go:Policy,e:sampling::Event)
    requires outputs(zs),setup(s,u,rs,zs.len(),p),
    ensures ({let n=zs.len();let c=count(n,row(s,zs,rs,p,go,e));
        let target=sampling::hit(e,reference(s.out,s.at,zs,go))*vol(n);
        c*choices()<=target*choices()+vol(n)*budget(n,u.len()) &&
        target*choices()<=c*choices()+vol(n)*budget(n,u.len())})
{
    let n=zs.len();let f=row(s,zs,rs,p,go,e);let g=|qs:Seq<nat>|!f(qs);
    let ideal=sampling::hit(e,reference(s.out,s.at,zs,go));
    let mismatch=if ideal==1 {g} else {f};
    assert forall|qs:Seq<nat>| sized(qs,n) && #[trigger] mismatch(qs) implies hit(keys(zs,qs),u) by {
        let ts=tape(zs,qs,rs);
        assert forall|i:int| 0<=i<n implies legal(#[trigger] ts[i]) by {assert(ts[i]==Ticket{z:zs[i],q:qs[i],r:rs[i]});}
        assert(labels(ts) =~= keys(zs,qs));assert(inputs(ts) =~= zs);
        if !hit(keys(zs,qs),u) {coupled(s,ts,p,go,u);}
    }
    collision_bound(zs,u,mismatch);partition(n,f,g);capacity(n,f);
    if ideal==1 {assert(mismatch==g);} else {assert(mismatch==f);}
    assert(ideal<=1);
    deviation(count(n,f),count(n,g),vol(n),choices(),budget(n,u.len()),ideal);
}
pub proof fn actual_first_collision(s:State,u:Seq<nat>,zs:Seq<nat>,rs:Seq<nat>,p:spec_fn(nat)->Perm,go:Policy)
    requires outputs(zs),setup(s,u,rs,zs.len(),p),
    ensures ({let n=zs.len();let f:Test=|qs:Seq<nat>|observed_collision(s,tape(zs,qs,rs),p,go,u);
        count(n,f)*choices()<=vol(n)*budget(n,u.len())})
{
    let n=zs.len();let f:Test=|qs:Seq<nat>|observed_collision(s,tape(zs,qs,rs),p,go,u);
    assert forall|qs:Seq<nat>| sized(qs,n) && #[trigger] f(qs) implies hit(keys(zs,qs),u) by {
        let ts=tape(zs,qs,rs);
        assert forall|i:int| 0<=i<n implies legal(#[trigger] ts[i]) by {assert(ts[i]==Ticket{z:zs[i],q:qs[i],r:rs[i]});}
        assert(labels(ts) =~= keys(zs,qs));
        if !hit(keys(zs,qs),u) {coupled(s,ts,p,go,u);}
    }
    collision_bound(zs,u,f);
}
pub type Weight=spec_fn(Seq<nat>)->nat;
pub open spec fn add_z(z:nat,w:Weight)->Weight {|zs:Seq<nat>|w(seq![z]+zs)}
pub open spec fn integral(n:nat,w:Weight)->nat decreases n,0nat,0nat {
    if n==0 {w(Seq::empty())} else {sum((n-1) as nat,w,total())}
}
pub open spec fn sum(n:nat,w:Weight,j:nat)->nat decreases n,1nat,j {
    if j==0 {0} else {let k=(j-1) as nat;sum(n,w,k)+integral(n,add_z(k,w))}
}
pub open spec fn bounded(n:nat,a:Weight,c:Weight,h:nat,v:nat,d:nat)->bool {
    forall|zs:Seq<nat>| zs.len()==n && outputs(zs) ==> #[trigger] a(zs)*h<=c(zs)*v+d
}
#[verifier::nonlinear]
pub proof fn mixture(n:nat,a:Weight,c:Weight,h:nat,v:nat,d:nat)
    requires bounded(n,a,c,h,v,d),
    ensures integral(n,a)*h<=integral(n,c)*v+power(total(),n)*d,decreases n,0nat,0nat
{
    if n==0 {let e=Seq::empty();assert(outputs(e));assert(a(e)*h<=c(e)*v+d);}
    else {mixture_sum((n-1) as nat,a,c,h,v,d,total());}
}
#[verifier::nonlinear]
proof fn mixture_sum(n:nat,a:Weight,c:Weight,h:nat,v:nat,d:nat,j:nat)
    requires bounded(n+1,a,c,h,v,d),j<=total(),
    ensures sum(n,a,j)*h<=sum(n,c,j)*v+j*power(total(),n)*d,decreases n,1nat,j
{
    if j>0 {let k=(j-1) as nat;mixture_sum(n,a,c,h,v,d,k);
        assert forall|zs:Seq<nat>| zs.len()==n && outputs(zs) implies #[trigger] add_z(k,a)(zs)*h<=add_z(k,c)(zs)*v+d by {
            let full=seq![k]+zs;assert forall|i:int| 0<=i<full.len() implies #[trigger] full[i]<total() by {if i>0 {assert(full[i]==zs[i-1]);}}
            assert(a(full)*h<=c(full)*v+d);
        }
        mixture(n,add_z(k,a),add_z(k,c),h,v,d);
    }
}
pub open spec fn run_all()->Policy {|_:nat,_:Outcome|true}
pub open spec fn exact(n:nat,o:Outcome,e:sampling::Event)->nat {
    match o {Outcome::Waiting(k)=>sampling::mass(n,k,e),_=>power(total(),n)*sampling::hit(e,o)}
}
pub open spec fn represents(n:nat,o:Outcome,a:nat,e:sampling::Event,w:Weight)->bool {
    forall|zs:Seq<nat>| zs.len()==n && outputs(zs) ==> #[trigger] w(zs)==sampling::hit(e,reference(o,a,zs,run_all()))
}
#[verifier::nonlinear]
pub proof fn reference_mass(n:nat,o:Outcome,a:nat,e:sampling::Event,w:Weight)
    requires represents(n,o,a,e,w),o is Waiting ==> o->Waiting_0<=99,
    ensures integral(n,w)==exact(n,o,e),decreases n,0nat,0nat
{
    if n==0 {let zs=Seq::empty();assert(outputs(zs));assert(w(zs)==sampling::hit(e,o));}
    else {reference_sum((n-1) as nat,o,a,e,w,total());}
}
#[verifier::nonlinear]
proof fn reference_sum(n:nat,o:Outcome,a:nat,e:sampling::Event,w:Weight,j:nat)
    requires represents(n+1,o,a,e,w),o is Waiting ==> o->Waiting_0<=99,j<=total(),
    ensures sum(n,w,j)==match o {Outcome::Waiting(k)=>sampling::upto(n,k,e,j),_=>j*power(total(),n)*sampling::hit(e,o)},
    decreases n,1nat,j
{
    if j>0 {let z=(j-1) as nat;reference_sum(n,o,a,e,w,z);
        let after=move_out(o,a,support::decode(z));
        assert forall|zs:Seq<nat>| zs.len()==n && outputs(zs) implies #[trigger] add_z(z,w)(zs)==sampling::hit(e,reference(after,a+1,zs,run_all())) by {
            let full=seq![z]+zs;assert forall|i:int| 0<=i<full.len() implies #[trigger] full[i]<total() by {if i>0 {assert(full[i]==zs[i-1]);}}
            assert(w(full)==sampling::hit(e,reference(o,a,full,run_all())));assert(full.drop_first() =~= zs);
        }
        if o is Waiting {let k=o->Waiting_0;support::source_ticket(z,k,a as int);support::source_ticket(z,k,0);
            assert(exact(n,after,e)==sampling::branch(n,k,e,z));
            assert(sampling::upto(n,k,e,j)==sampling::upto(n,k,e,z)+sampling::branch(n,k,e,z));
        }
        reference_mass(n,after,a+1,e,add_z(z,w));
    }
}
// Both sides are integer counts with the common (T*H)^n denominator.
// The r tickets and residual permutations may be fixed arbitrarily before
// sampling z and q; averaging over those independent choices preserves this bound.
#[verifier::nonlinear]
pub proof fn source_transfer(n:nat,k:nat,v:nat,db:Map<nat,Entry>,forbidden:Seq<nat>,rs:Seq<nat>,
        p:spec_fn(nat)->Perm,e:sampling::Event)
    requires !forbidden.contains(k),sound_db(db),setup(seed(k,v,db),forbidden.push(k),rs,n,p),
    ensures ({let s=seed(k,v,db);let a:Weight=|zs:Seq<nat>|count(n,row(s,zs,rs,p,run_all(),e));
        let c=integral(n,a);let target=sampling::mass(n,0,e)*vol(n);let error=power(total(),n)*vol(n)*budget(n,forbidden.len()+1);
        c*choices()<=target*choices()+error && target*choices()<=c*choices()+error})
{
    let s=seed(k,v,db);let u=forbidden.push(k);
    let a:Weight=|zs:Seq<nat>|count(n,row(s,zs,rs,p,run_all(),e));
    let c:Weight=|zs:Seq<nat>|sampling::hit(e,reference(s.out,0,zs,run_all()));
    let h=choices();let l=vol(n)*h;let d=vol(n)*budget(n,u.len());
    assert forall|zs:Seq<nat>| zs.len()==n && outputs(zs) implies #[trigger] a(zs)*h<=c(zs)*l+d by {
        exact_row(s,u,zs,rs,p,run_all(),e);
    }
    assert forall|zs:Seq<nat>| zs.len()==n && outputs(zs) implies #[trigger] c(zs)*l<=a(zs)*h+d by {
        exact_row(s,u,zs,rs,p,run_all(),e);
    }
    mixture(n,a,c,h,l,d);mixture(n,c,a,l,h,d);reference_mass(n,s.out,0,e,c);
}
} // verus!
