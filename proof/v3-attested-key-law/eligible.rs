//! Filter an allocation row by row, preserving ticket capacities and partitioning its mass.
use vstd::prelude::*;
use crate::{allocations as a,source_mass as src,probability::Population};
verus! {
pub type Keep=spec_fn(nat)->bool;
pub open spec fn select(z:a::Allocate,keep:Keep)->a::Allocate {
    |i:nat|if keep(i){z(i)}else{a::zero()}
}
pub open spec fn excluded(z:a::Allocate,keep:Keep)->a::Allocate {select(z,|i:nat|!keep(i))}
pub proof fn columns(z:a::Allocate,keep:Keep,n:nat,i:nat,j:nat)
    ensures a::col(n,z)(i,j)==a::col(n,select(z,keep))(i,j)+a::col(n,excluded(z,keep))(i,j),
    decreases n,
{
    if n>0 {let p=(n-1) as nat;columns(z,keep,p,i,j);if keep(p){}}
}
pub proof fn partition(a:Population,b:Population,z:a::Allocate,keep:Keep,n:nat)
    ensures ({
        let before=src::total(a,b,a::col(n,z));let retained=src::total(a,b,a::col(n,select(z,keep)));
        let removed=src::total(a,b,a::col(n,excluded(z,keep)));
        &&& before==retained+removed
    }),
{
    let all=a::col(n,z);let l=a::col(n,select(z,keep));let r=a::col(n,excluded(z,keep));
    assert forall|i:nat,j:nat| #[trigger] all(i,j)==a::add(l,r)(i,j) by {columns(z,keep,n,i,j);}
    assert(all =~= a::add(l,r));a::plus(a,b,l,r);
}
pub proof fn complement(a:Population,b:Population,z:a::Allocate,keep:Keep,n:nat,all:nat)
    requires src::total(a,b,a::col(n,z))<=all,
    ensures ({
        let before=src::total(a,b,a::col(n,z));let retained=src::total(a,b,a::col(n,select(z,keep)));
        let removed=src::total(a,b,a::col(n,excluded(z,keep)));
        &&& (all-retained) as nat==(all-before) as nat+removed
    }),
{partition(a,b,z,keep,n);}
pub proof fn bounded(a:Population,b:Population,x:src::Table,y:src::Table)
    requires forall|i:nat,j:nat|i<crate::key_law::tickets::size(a) && j<crate::key_law::tickets::size(b) ==> #[trigger] x(i,j)<=y(i,j),
    ensures src::total(a,b,x)<=src::total(a,b,y),
{
    let n=crate::key_law::tickets::size(a);let m=crate::key_law::tickets::size(b);
    let xx=|i:nat|crate::finite::sum(m,|j:nat|x(i,j));let yy=|i:nat|crate::finite::sum(m,|j:nat|y(i,j));
    assert forall|i:nat|i<n implies #[trigger] xx(i)<=yy(i) by {src::le(m,|j:nat|x(i,j),|j:nat|y(i,j));}
    src::le(n,xx,yy);
}
}
