// Each row fixes every output ticket and sixth-block ticket in advance.
// The only remaining independent choices in the row are ordered rekey pairs.
use vstd::prelude::*;
use crate::{permutation::*,law::power,support::total,coupling};
verus! {
pub type Test=spec_fn(Seq<nat>)->bool;
pub open spec fn vol(n:nat)->nat {power(choices(),n)}
pub open spec fn budget(n:nat,m:nat)->nat decreases n {
    if n==0 {0} else {m+budget((n-1) as nat,m+1)}
}
pub open spec fn sized(qs:Seq<nat>,n:nat)->bool {
    qs.len()==n && forall|i:int| 0<=i<n ==> #[trigger] qs[i]<choices()
}
pub open spec fn pref(q:nat,f:Test)->Test { |qs:Seq<nat>|f(seq![q]+qs) }
pub open spec fn count(n:nat,f:Test)->nat decreases n,0nat,0nat {
    if n==0 {if f(Seq::empty()) {1} else {0}} else {fold((n-1) as nat,f,choices())}
}
pub open spec fn fold(n:nat,f:Test,k:nat)->nat decreases n,1nat,k {
    if k==0 {0} else {let j=(k-1) as nat;fold(n,f,j)+count(n,pref(j,f))}
}
pub proof fn capacity(n:nat,f:Test)
    ensures count(n,f)<=vol(n),decreases n,0nat,0nat
{
    if n>0 {capacity_prefix((n-1) as nat,f,choices());}
}
#[verifier::nonlinear]
proof fn capacity_prefix(n:nat,f:Test,k:nat)
    ensures fold(n,f,k)<=k*vol(n), decreases n,1nat,k
{
    if k>0 {let j=(k-1) as nat;capacity_prefix(n,f,j);capacity(n,pref(j,f));}
}
pub open spec fn matches(z:nat,key:nat,k:nat)->nat decreases k {
    if k==0 {0} else {let j=(k-1) as nat;matches(z,key,j)+if next_key(z,j)==key {1nat}else{0nat}}
}
proof fn no_match(z:nat,key:nat,k:nat)
    requires forall|q:nat| q<k ==> #[trigger] next_key(z,q)!=key,
    ensures matches(z,key,k)==0,decreases k
{
    if k>0 {let q=(k-1) as nat;assert(next_key(z,q)!=key);no_match(z,key,q);}
}
pub proof fn one_label(z:nat,key:nat,k:nat)
    requires z<total(),k<=choices(),
    ensures matches(z,key,k)<=1, decreases k
{
    if k>0 {let j=(k-1) as nat;
        if next_key(z,j)==key {
            assert forall|q:nat| q<j implies #[trigger] next_key(z,q)!=key by {
                if next_key(z,q)==key {pair_unique(z,q,j);}
            }
            no_match(z,key,j);
        } else {one_label(z,key,j);}
    }
}
pub open spec fn hits(z:nat,used:Seq<nat>,k:nat)->nat decreases k {
    if k==0 {0} else {let j=(k-1) as nat;hits(z,used,j)+if used.contains(next_key(z,j)){1nat}else{0nat}}
}
proof fn add_label(z:nat,used:Seq<nat>,key:nat,k:nat)
    ensures hits(z,used.push(key),k)<=hits(z,used,k)+matches(z,key,k),decreases k
{
    if k>0 {let j=(k-1) as nat;add_label(z,used,key,j);}
}
pub proof fn forbidden(z:nat,used:Seq<nat>,k:nat)
    requires z<total(),k<=choices(),
    ensures hits(z,used,k)<=used.len(),decreases used.len()+k
{
    if used.len()>0 {let u=used.drop_last();let key=used.last();assert(u.push(key)==used);
        add_label(z,u,key,k);one_label(z,key,k);forbidden(z,u,k);
    } else if k>0 {forbidden(z,used,(k-1) as nat);}
}
pub open spec fn keys(zs:Seq<nat>,qs:Seq<nat>)->Seq<nat> {
    Seq::new(zs.len(),|i:int|next_key(zs[i],qs[i]))
}
pub open spec fn restricted(zs:Seq<nat>,u:Seq<nat>,f:Test)->bool {
    forall|qs:Seq<nat>| sized(qs,zs.len()) && #[trigger] f(qs) ==> coupling::hit(keys(zs,qs),u)
}
pub open spec fn outputs(zs:Seq<nat>)->bool {
    forall|i:int| 0<=i<zs.len() ==> #[trigger] zs[i]<total()
}
pub proof fn lift(zs:Seq<nat>,u:Seq<nat>,f:Test,q:nat)
    requires zs.len()>0,restricted(zs,u,f),q<choices(),!u.contains(next_key(zs[0],q)),
    ensures restricted(zs.drop_first(),u.push(next_key(zs[0],q)),pref(q,f))
{
    let rest=zs.drop_first();let key=next_key(zs[0],q);
    assert forall|qs:Seq<nat>| sized(qs,rest.len()) && #[trigger] pref(q,f)(qs)
        implies coupling::hit(keys(rest,qs),u.push(key)) by {
        let full=seq![q]+qs;
        assert forall|i:int| 0<=i<zs.len() implies #[trigger] full[i]<choices() by {
            if i>0 {assert(full[i]==qs[i-1]);}
        }
        assert(sized(full,zs.len()));assert(coupling::hit(keys(zs,full),u));
        assert(keys(rest,qs) =~= keys(zs,full).drop_first());
    }
}
// Isolate polynomial arithmetic from the quantified table/counting facts.
#[verifier::nonlinear]
proof fn full_algebra(x:nat,h:nat,w:nat,t:nat,m:nat,y:nat)
    requires x*h<=h*w*t+y*h*w,y<=m,ensures x*h<=(h*w)*(m+t)
{}
#[verifier::nonlinear]
proof fn step_algebra(x:nat,c:nat,h:nat,k:nat,w:nat,t:nat,y:nat,bad:bool)
    requires x*h<=k*w*t+y*h*w, if bad {c<=w} else {c*h<=w*t},
    ensures (x+c)*h<=(k+1)*w*t+(y+if bad {1nat}else{0nat})*h*w
{}
pub proof fn collision_bound(zs:Seq<nat>,u:Seq<nat>,f:Test)
    requires outputs(zs),restricted(zs,u,f),
    ensures count(zs.len(),f)*choices()<=vol(zs.len())*budget(zs.len(),u.len()),
    decreases zs.len(),2nat,0nat
{
    if zs.len()==0 {
        let e=Seq::empty();assert(sized(e,0));
        if f(e) {assert(coupling::hit(keys(zs,e),u));}
        assert(count(0,f)==0);assert(budget(0,u.len())==0); assert(vol(0)==1);
    } else {
        let n=(zs.len()-1) as nat;
        collision_prefix(zs,u,f,choices());forbidden(zs[0],u,choices());
        assert(vol(zs.len())==choices()*vol(n));
        assert(budget(zs.len(),u.len())==u.len()+budget(n,u.len()+1));
        full_algebra(count(zs.len(),f),choices(),vol(n),budget(n,u.len()+1),u.len(),hits(zs[0],u,choices()));
    }
}
proof fn collision_prefix(zs:Seq<nat>,u:Seq<nat>,f:Test,k:nat)
    requires zs.len()>0,outputs(zs),restricted(zs,u,f),k<=choices(),
    ensures ({let n=(zs.len()-1) as nat;
        fold(n,f,k)*choices()<=k*vol(n)*budget(n,u.len()+1)+hits(zs[0],u,k)*choices()*vol(n)}),
    decreases zs.len(),1nat,k
{
    if k>0 {let j=(k-1) as nat;let n=(zs.len()-1) as nat;let key=next_key(zs[0],j);
        collision_prefix(zs,u,f,j);
        if u.contains(key) {capacity(n,pref(j,f));}
        else {let rest=zs.drop_first();
            assert forall|i:int| 0<=i<rest.len() implies #[trigger] rest[i]<total() by {assert(rest[i]==zs[i+1]);}
            lift(zs,u,f,j);collision_bound(rest,u.push(key),pref(j,f));
        }
        assert(fold(n,f,k)==fold(n,f,j)+count(n,pref(j,f)));
        assert(hits(zs[0],u,k)==hits(zs[0],u,j)+(if u.contains(key){1nat}else{0nat}));
        step_algebra(fold(n,f,j),count(n,pref(j,f)),choices(),j,vol(n),budget(n,u.len()+1),hits(zs[0],u,j),u.contains(key));
    } else {let n=(zs.len()-1) as nat;assert(fold(n,f,0)==0 && hits(zs[0],u,0)==0);}
}
// The factor of two here keeps the triangular closed form integral.
#[verifier::nonlinear]
pub proof fn triangular(n:nat,m:nat)
    ensures 2*budget(n,m)==2*n*m+n*(n-1),decreases n
{
    if n>0 {triangular((n-1) as nat,m+1);}
}
#[verifier::nonlinear]
pub proof fn hundred(f:nat)
    ensures budget(100,f+1)==100*f+5050,budget(99,f+1)==99*f+4950,
        5050*0x8000000000000000000000000000000000000000000000000000000000000nat<choices()
{triangular(100,f+1);triangular(99,f+1);}
// Complementary events partition all H^n ordered pair tapes.
pub proof fn partition(n:nat,f:Test,g:Test)
    requires forall|qs:Seq<nat>| sized(qs,n) ==> #[trigger] f(qs)!=g(qs),
    ensures count(n,f)+count(n,g)==vol(n),decreases n,0nat,0nat
{
    if n==0 {assert(sized(Seq::empty(),0));} else {partition_prefix((n-1) as nat,f,g,choices());}
}
#[verifier::nonlinear]
proof fn partition_prefix(n:nat,f:Test,g:Test,k:nat)
    requires k<=choices(),forall|qs:Seq<nat>| sized(qs,n+1) ==> #[trigger] f(qs)!=g(qs),
    ensures fold(n,f,k)+fold(n,g,k)==k*vol(n), decreases n,1nat,k
{
    if k>0 {let j=(k-1) as nat;partition_prefix(n,f,g,j);
        assert forall|qs:Seq<nat>| sized(qs,n) implies #[trigger] pref(j,f)(qs)!=pref(j,g)(qs) by {
            let full=seq![j]+qs;
            assert forall|i:int| 0<=i<n+1 implies #[trigger] full[i]<choices() by {if i>0 {assert(full[i]==qs[i-1]);}}
            assert(sized(full,n+1));assert(f(full)!=g(full));
        }
        partition(n,pref(j,f),pref(j,g));
    }
}
} // verus!
