pub mod midpoint_distance {
use super::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
verus! {
// Each arm retains its own A*W issuer discrepancy numerator. The center assigns
// one half of the common per-test packet comparison to either reference.
pub open spec fn close(a:nat,w:nat,x:nat,n:nat,sim:nat,discard:nat,issuer:int,middle:nat)->bool {
    let loss=(n-discard)*(2*issuer+a*middle)+2*(a*w)*discard;
    -loss<=2*w*(n*x-a*sim)<=loss
}
pub proof fn side(a:nat,w:nat,x:nat,u:nat,v:nat,n:nat,mass:nat,z:nat,sim:nat,m:nat,issuer:int,middle:nat)
    requires 0<mass,0<w,x<=a,m<=1,0<=issuer,
        -issuer<=w*x-a*u<=issuer, u<=v+middle,v<=u+middle,
        (2*w)*z==mass*(u+v),sim==(n/mass)*z+(n%mass)*m,
    ensures close(a,w,x,n,sim,n%mass,issuer,middle),
{
    let k=n/mass;let j=n%mass; let kept=k*mass;
    lemma_fundamental_div_mod(n as int,mass as int);
    assert(n==kept+j) by(nonlinear_arith) requires n==mass*k+j,kept==k*mass;
    let center=2*w*x-a*(u+v);let per=2*issuer+a*middle;
    assert(-per<=center<=per) by(nonlinear_arith)
        requires -issuer<=w*x-a*u<=issuer,u<=v+middle,v<=u+middle,center==2*w*x-a*(u+v),per==2*issuer+a*middle;
    let d=x as int-a*m;
    assert(-a<=d<=a) by(nonlinear_arith) requires x<=a,m<=1,d==x as int-a*m;
    assert(-(kept*per)<=kept*center<=kept*per) by(nonlinear_arith) requires -per<=center<=per;
    let tail=2*w*j;
    assert(-(tail*a)<=tail*d<=tail*a) by(nonlinear_arith) requires -a<=d<=a;
    let bulk=a*(2*w*z);
    assert(bulk==a*(mass*(u+v))) by {assert(2*w*z==mass*(u+v));}
    assert(2*w*(n*x-a*sim)==2*w*n*x-k*bulk-(2*w*j)*a*m) by(nonlinear_arith)
        requires sim==k*z+j*m,bulk==a*(2*w*z);
    assert(k*bulk==kept*a*(u+v)) by(nonlinear_arith)
        requires bulk==a*(mass*(u+v)),kept==k*mass;
    assert(2*w*n*x==2*w*kept*x+2*w*j*x) by(nonlinear_arith) requires n==kept+j;
    assert(kept*center==2*w*kept*x-kept*a*(u+v)) by(nonlinear_arith)
        requires center==2*w*x-a*(u+v);
    assert(tail*d==2*w*j*x-(2*w*j)*a*m) by(nonlinear_arith)
        requires tail==2*w*j,d==x as int-a*m;
    assert(kept==(n-j) && tail*a==2*(a*w)*j) by(nonlinear_arith) requires n==kept+j,tail==2*w*j;
}
}
}
