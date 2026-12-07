// Child of the original single-cut duality module.
use super::*;
verus! {
pub type Path=Seq<(int,int)>;
pub type Values=spec_fn(Path)->nat;
pub type Plans=spec_fn(Path)->Flow;
pub type Caps=spec_fn(Path)->Vector;

pub struct Tree {
    pub horizon:nat,
    pub active:spec_fn(Path)->bool,
    pub native:Values,
    pub game:Values,
    pub left:Caps,
    pub right:Caps,
    pub terminal:Values,
}
pub open spec fn next(v:Values,p:Path)->Matrix {
    |i:int,j:int|v(p.push((i,j)))
}
pub open spec fn closed(t:Tree,p:Path)->bool {
    forall|i:int,j:int| 0<=i<(t.native)(p) && 0<=j<(t.game)(p)
        ==> #[trigger] (t.active)(p.push((i,j)))
}
pub open spec fn state(t:Tree,v:Values,pi:Plans,l:Caps,r:Caps,p:Path)->bool {
    if p.len()==t.horizon {
        v(p)==(t.terminal)(p)
    }else{
        let n=(t.native)(p);let m=(t.game)(p);let s=(t.left)(p);let d=(t.right)(p);
        let x=pi(p);let gain=next(v,p);
        &&& closed(t,p) && valid_plan(n,m,x,s,d) && dual(n,m,gain,l(p),r(p))
        &&& v(p)==value(n,m,x,gain) && v(p)==price(n,m,s,d,l(p),r(p))
    }
}
pub open spec fn policy(t:Tree,v:Values,pi:Plans,p:Path)->bool {
    if p.len()==t.horizon {
        v(p)==(t.terminal)(p)
    }else{
        let n=(t.native)(p);let m=(t.game)(p);
        valid_plan(n,m,pi(p),(t.left)(p),(t.right)(p))
            && v(p)==value(n,m,pi(p),next(v,p))
    }
}

pub proof fn monotone(n:nat,m:nat,x:Flow,lo:Matrix,hi:Matrix)
    requires forall|i:int,j:int| 0<=i<n && 0<=j<m ==> #[trigger] lo(i,j)<=hi(i,j),
    ensures value(n,m,x,lo)<=value(n,m,x,hi),
{
    let a=|i:int|sum(m,|j:int|x(i,j)*lo(i,j));
    let b=|i:int|sum(m,|j:int|x(i,j)*hi(i,j));
    assert forall|i:int|0<=i<n implies #[trigger] a(i)<=b(i) by {
        let low=|j:int|x(i,j)*lo(i,j);let high=|j:int|x(i,j)*hi(i,j);
        assert forall|j:int|0<=j<m implies #[trigger] low(j)<=high(j) by {
            assert(lo(i,j)<=hi(i,j));
            assert(x(i,j)*lo(i,j)<=x(i,j)*hi(i,j)) by(nonlinear_arith) requires x(i,j)>=0,lo(i,j)<=hi(i,j);
        }
        less(m,low,high);
    }
    less(n,a,b);
}

/// Policies can depend on the entire pair of observed histories. They have
/// exactly one distribution on a shared public-history node.
pub proof fn backward(t:Tree,p:Path,v:Values,x:Plans,l:Caps,r:Caps,w:Values,y:Plans)
    requires p.len()<=t.horizon,(t.active)(p),
        forall|q:Path| q.len()<=t.horizon && (t.active)(q) ==> #[trigger] state(t,v,x,l,r,q),
        forall|q:Path| q.len()<=t.horizon && (t.active)(q) ==> #[trigger] policy(t,w,y,q),
    ensures w(p)<=v(p),
    decreases t.horizon-p.len(),
{
    assert(state(t,v,x,l,r,p));assert(policy(t,w,y,p));
    if p.len()<t.horizon {
        let n=(t.native)(p);let m=(t.game)(p);let yc=y(p);
        let lo=next(w,p);let hi=next(v,p);
        assert forall|i:int,j:int|0<=i<n && 0<=j<m implies #[trigger] lo(i,j)<=hi(i,j) by {
            let child=p.push((i,j));assert((t.active)(child));
            backward(t,child,v,x,l,r,w,y);
        }
        monotone(n,m,yc,lo,hi);
        upper(n,m,yc,(t.left)(p),(t.right)(p),hi,l(p),r(p));
    }
}
}
