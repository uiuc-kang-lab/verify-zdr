// A source output already returned on the first call cannot be changed by a later rekey.
use vstd::prelude::*;
use crate::{mass::*,transfer::*,coupling::*,permutation::*,support::{self,total,accepted,over},sampling,law::power,history::Outcome};
verus! {
proof fn zero(n:nat,f:Test)
    requires forall|qs:Seq<nat>| sized(qs,n) ==> !#[trigger] f(qs),
    ensures count(n,f)==0,decreases n,0nat,0nat
{
    if n==0 {assert(sized(Seq::empty(),0));} else {zero_sum((n-1) as nat,f,choices());}
}
proof fn zero_sum(n:nat,f:Test,j:nat)
    requires forall|qs:Seq<nat>| sized(qs,n+1) ==> !#[trigger] f(qs),j<=choices(),
    ensures fold(n,f,j)==0,decreases n,1nat,j
{
    if j>0 {let k=(j-1) as nat;zero_sum(n,f,k);
        assert forall|qs:Seq<nat>| sized(qs,n) implies !#[trigger] pref(k,f)(qs) by {
            let full=seq![k]+qs;assert forall|i:int| 0<=i<n+1 implies #[trigger] full[i]<choices() by {
                if i>0 {assert(full[i]==qs[i-1]);}
            }assert(sized(full,n+1));assert(!f(full));
        }zero(n,pref(k,f));
    }
}
pub proof fn immediate(s:State,zs:Seq<nat>,rs:Seq<nat>,u:Seq<nat>,p:spec_fn(nat)->Perm,e:sampling::Event)
    requires s.out==Outcome::Waiting(0),zs.len()>0,zs[0]<accepted(),outputs(zs),setup(s,u,rs,zs.len(),p),
    ensures count(zs.len(),row(s,zs,rs,p,run_all(),e))==
         sampling::hit(e,reference(s.out,s.at,zs,run_all()))*vol(zs.len())
{
    let n=zs.len();let f=row(s,zs,rs,p,run_all(),e);let g=|qs:Seq<nat>|!f(qs);
    let ideal=sampling::hit(e,reference(s.out,s.at,zs,run_all()));let mismatch=if ideal==1 {g} else {f};
    assert forall|qs:Seq<nat>| sized(qs,n) implies !#[trigger] mismatch(qs) by {
        let ts=tape(zs,qs,rs);let t=ts[0];assert(legal(t));fresh_response(s,t,p(s.at));
        support::source_ticket(t.z,0,s.at as int);let after=advance(s,t,p(s.at));assert(after.out is Scale);
        assert(crate::coupling::real(after,ts.drop_first(),p,run_all())==after.out);
        assert(reference(after.out,s.at+1,zs.drop_first(),run_all())==after.out);
    }
    zero(n,mismatch);partition(n,f,g);assert(ideal<=1);
    if ideal==1 {assert(mismatch==g);} else {assert(mismatch==f);}
}
pub open spec fn high(j:nat)->nat {if j>accepted() {(j-accepted()) as nat} else {0nat}}
#[verifier::nonlinear]
proof fn guarded(n:nat,a:Weight,c:Weight,h:nat,v:nat,d:nat,j:nat)
    requires j<=total(),bounded(n+1,a,c,h,v,d),
        forall|zs:Seq<nat>| zs.len()==n+1 && outputs(zs) && zs[0]<accepted() ==> #[trigger] a(zs)*h<=c(zs)*v,
    ensures sum(n,a,j)*h<=sum(n,c,j)*v+high(j)*power(total(),n)*d,decreases j
{
    if j>0 {let k=(j-1) as nat;guarded(n,a,c,h,v,d,k);let error=if k<accepted(){0nat}else{d};
        assert forall|zs:Seq<nat>| zs.len()==n && outputs(zs) implies #[trigger] add_z(k,a)(zs)*h<=add_z(k,c)(zs)*v+error by {
            let full=seq![k]+zs;assert forall|i:int| 0<=i<full.len() implies #[trigger] full[i]<total() by {if i>0 {assert(full[i]==zs[i-1]);}}
            assert(a(full)*h<=c(full)*v+d);if k<accepted() {assert(a(full)*h<=c(full)*v);}
        }
        mixture(n,add_z(k,a),add_z(k,c),h,v,error);
    }
}
#[verifier::nonlinear]
pub proof fn retained_error(n:nat,k:nat,v:nat,db:Map<nat,Entry>,f:Seq<nat>,rs:Seq<nat>,p:spec_fn(nat)->Perm,e:sampling::Event)
    requires n>0,!f.contains(k),sound_db(db),setup(seed(k,v,db),f.push(k),rs,n,p),
    ensures ({let s=seed(k,v,db);let a:Weight=|zs:Seq<nat>|count(n,row(s,zs,rs,p,run_all(),e));
        let actual=integral(n,a);let target=sampling::mass(n,0,e)*vol(n);
        let err=over()*power(total(),(n-1) as nat)*vol(n)*budget(n,f.len()+1);
        actual*choices()<=target*choices()+err && target*choices()<=actual*choices()+err})
{
    let s=seed(k,v,db);let u=f.push(k);let n0=(n-1) as nat;
    let a:Weight=|zs:Seq<nat>|count(n,row(s,zs,rs,p,run_all(),e));
    let c:Weight=|zs:Seq<nat>|sampling::hit(e,reference(s.out,0,zs,run_all()));
    let h=choices();let w=vol(n)*h;let d=vol(n)*budget(n,u.len());
    assert forall|zs:Seq<nat>| zs.len()==n && outputs(zs) implies #[trigger] a(zs)*h<=c(zs)*w+d && c(zs)*w<=a(zs)*h+d by {exact_row(s,u,zs,rs,p,run_all(),e);}
    assert forall|zs:Seq<nat>| zs.len()==n && outputs(zs) && zs[0]<accepted() implies #[trigger] a(zs)*h==c(zs)*w by {immediate(s,zs,rs,u,p,e);}
    guarded(n0,a,c,h,w,d,total());guarded(n0,c,a,w,h,d,total());reference_mass(n,s.out,0,e,c);
    support::constants();assert(high(total())==over());
}
// The first over-range ticket waits; the immediately preceding ticket returns.
pub proof fn threshold_rows()
    ensures move_out(Outcome::Waiting(0),0,support::decode(accepted())) is Waiting,
            move_out(Outcome::Waiting(0),0,support::decode((accepted()-1) as nat)) is Scale,
            high(accepted()+1)==1,high(accepted())==0
{
    support::constants();support::source_ticket(accepted(),0,0);
    support::source_ticket((accepted()-1) as nat,0,0);
}
#[verifier::nonlinear]
pub proof fn hundred_bits()
    ensures 5050*over()*0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000nat<total()*choices()
{support::constants();support::attained_distance();}
} // verus!
