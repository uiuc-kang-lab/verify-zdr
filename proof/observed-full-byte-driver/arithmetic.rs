pub mod literal_cost {
use super::*;
verus! {
pub open spec fn close(a:nat,w:nat,x:nat,n:nat,sim:nat,j:nat,d:int,m:nat,e:nat)->bool{
    let budget=(n-j)*(2*d+a*m)+2*(a*w)*j+2*(w*n)*e;
    -budget<=2*w*(n*x-a*sim)<=budget
}
pub proof fn side(a:nat,w:nat,x:nat,old:nat,n:nat,sim:nat,j:nat,d:int,m:nat,e:nat)
    requires midpoint_distance::close(a,w,old,n,sim,j,d,m),x<=old+e,old<=x+e,
    ensures close(a,w,x,n,sim,j,d,m,e),
{
    let v=(n-j)*(2*d+a*m)+2*(a*w)*j;let q=x as int-old;let oldgap=2*w*(n*old-a*sim);
    assert(2*w*(n*x-a*sim)==oldgap+2*(w*n)*q) by(nonlinear_arith)
        requires q==x as int-old,oldgap==2*w*(n*old-a*sim);
    assert(-(2*(w*n)*e)<=2*(w*n)*q<=2*(w*n)*e) by(nonlinear_arith) requires -(e as int)<=q<=e;
}
}
}
