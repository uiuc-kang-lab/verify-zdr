// Capacity accounting for a partial association of two finite populations.
// Each cell carries tickets in units of 1/(ideal_total * game_total).
use vstd::prelude::*;

verus! {
pub type Line = spec_fn(int)->nat;
pub type Grid = spec_fn(int,int)->nat;

pub open spec fn sum(n:nat,f:Line)->nat decreases n {
    if n==0 {0} else {sum((n-1) as nat,f)+f(n-1)}
}

pub proof fn same(n:nat,f:Line,g:Line)
    requires forall|k:int| 0<=k<n ==> #[trigger] f(k)==g(k),
    ensures sum(n,f)==sum(n,g), decreases n,
{if n>0{same((n-1) as nat,f,g);}}

pub proof fn monotone(n:nat,f:Line,g:Line)
    requires forall|k:int| 0<=k<n ==> #[trigger] f(k)<=g(k),
    ensures sum(n,f)<=sum(n,g), decreases n,
{if n>0{monotone((n-1) as nat,f,g);}}

pub proof fn plus(n:nat,f:Line,g:Line)
    ensures sum(n,|k:int| f(k)+g(k))==sum(n,f)+sum(n,g),decreases n,
{if n>0{plus((n-1) as nat,f,g);}}

pub proof fn scale(n:nat,f:Line,v:nat)
    ensures sum(n,|k:int| f(k)*v)==sum(n,f)*v,decreases n,
{
    if n>0 {
        let h=|k:int|f(k)*v;
        assert(sum(n,h)==sum((n-1) as nat,h)+f(n-1)*v);
        assert(sum(n,f)==sum((n-1) as nat,f)+f(n-1));
        scale((n-1) as nat,f,v);
        assert((sum((n-1) as nat,f)+f(n-1))*v==sum((n-1) as nat,f)*v+f(n-1)*v) by(nonlinear_arith);
    } else {assert(0nat*v==0) by(nonlinear_arith);}
}

proof fn zero(n:nat)
    ensures sum(n,|_:int|0nat)==0,decreases n,
{if n>0{zero((n-1) as nat);}}

proof fn swap(n:nat,m:nat,f:Grid)
    ensures sum(n,|i:int|sum(m,|j:int|f(i,j)))==sum(m,|j:int|sum(n,|i:int|f(i,j))),
    decreases n,
{
    if n>0 {
        let small=(n-1) as nat;
        swap(small,m,f);
        let prev=|j:int|sum(small,|i:int|f(i,j));
        let last=|j:int|f(small as int,j);
        let cur=|j:int|sum(n,|i:int|f(i,j));
        same(m,cur,|j:int|prev(j)+last(j));
        plus(m,prev,last);
    } else {
        same(m,|j:int|sum(n,|i:int|f(i,j)),|_:int|0nat);
        zero(m);
    }
}

pub struct Sheet {
    pub mass: Grid,
    pub bad: spec_fn(int,int)->bool,
    pub hit: spec_fn(int)->bool,
    pub loss: spec_fn(int)->bool,
    pub ideal:Line,
    pub game:Line,
}
impl Sheet {
    pub open spec fn amount(self,i:int,j:int)->nat {(self.mass)(i,j)}
    pub open spec fn row(self,m:nat,i:int)->nat {sum(m,|j:int|(self.mass)(i,j))}
    pub open spec fn column(self,n:nat,j:int)->nat {sum(n,|i:int|(self.mass)(i,j))}
    pub open spec fn good(self,i:int,j:int)->nat {
        if (self.hit)(i) && !(self.bad)(i,j) {(self.mass)(i,j)} else {0}
    }
    pub open spec fn residual(self,m:nat,g:nat,i:int)->nat {
        if !(self.hit)(i){0} else {
            ((self.ideal)(i)*g-self.row(m,i)) as nat
            + sum(m,|j:int|if (self.bad)(i,j) {(self.mass)(i,j)}else{0})
        }
    }
}

proof fn decompose(s:Sheet,m:nat,g:nat,i:int)
    requires s.row(m,i)<=(s.ideal)(i)*g,
    ensures (if (s.hit)(i) {(s.ideal)(i)*g} else {0nat})
            ==s.residual(m,g,i)+sum(m,|j:int|s.good(i,j)),
{
    let good=|j:int|s.good(i,j);
    if (s.hit)(i) {
        let bad=|j:int|if (s.bad)(i,j){(s.mass)(i,j)}else{0};
        same(m,|j:int|(s.mass)(i,j),|j:int|bad(j)+good(j));
        plus(m,bad,good);
    } else {
        same(m,good,|_:int|0nat);
        zero(m);
    }
}

pub proof fn charge_once(s:Sheet,n:nat,m:nat,ideal_total:nat,game_total:nat)
    requires forall|i:int| 0<=i<n ==> #[trigger] s.row(m,i)<=(s.ideal)(i)*game_total,
        forall|j:int| 0<=j<m ==> #[trigger] s.column(n,j)<=(s.game)(j)*ideal_total,
        forall|i:int,j:int| 0<=i<n && 0<=j<m && #[trigger] s.amount(i,j)>0
             && (s.hit)(i) && !(s.bad)(i,j) ==> (s.loss)(j),
    ensures sum(n,|i:int|if (s.hit)(i){(s.ideal)(i)}else{0})*game_total
        <=sum(n,|i:int|s.residual(m,game_total,i))
        +sum(m,|j:int|if (s.loss)(j){(s.game)(j)}else{0})*ideal_total,
{
    let h=|i:int|if (s.hit)(i){(s.ideal)(i)}else{0};
    let u=|i:int|s.residual(m,game_total,i);
    let v=|i:int|sum(m,|j:int|s.good(i,j));
    let l=|j:int|if (s.loss)(j){(s.game)(j)}else{0};
    assert forall|i:int|0<=i<n implies (#[trigger] h(i))*game_total==u(i)+v(i) by {
        decompose(s,m,game_total,i);
    }
    same(n,|i:int|h(i)*game_total,|i:int|u(i)+v(i));
    plus(n,u,v);scale(n,h,game_total);
    let col=|j:int|sum(n,|i:int|s.good(i,j));
    let cells=|i:int,j:int|s.good(i,j);
    swap(n,m,cells);
    let byrow=|i:int|sum(m,|j:int|cells(i,j));
    let bycol=|j:int|sum(n,|i:int|cells(i,j));
    assert forall|i:int|0<=i<n implies (#[trigger]v(i))==byrow(i) by {
        same(m,|j:int|s.good(i,j),|j:int|cells(i,j));
    }
    assert forall|j:int|0<=j<m implies (#[trigger]col(j))==bycol(j) by {
        same(n,|i:int|s.good(i,j),|i:int|cells(i,j));
    }
    same(n,v,byrow);same(m,col,bycol);
    assert forall|j:int|0<=j<m implies (#[trigger] col(j))<=l(j)*ideal_total by {
        let good=|i:int|s.good(i,j);
        if (s.loss)(j){
            monotone(n,good,|i:int|(s.mass)(i,j));
            assert(s.column(n,j)<=(s.game)(j)*ideal_total);
            assert(col(j)<=s.column(n,j));
        } else {
            assert forall|i:int|0<=i<n implies (#[trigger] good(i))==0 by {if s.amount(i,j)>0 {}}
            same(n,good,|_:int|0nat);zero(n);assert(l(j)==0);assert(l(j)*ideal_total==0) by(nonlinear_arith) requires l(j)==0;
        }
    }
    monotone(m,col,|j:int|l(j)*ideal_total);scale(m,l,ideal_total);
    assert(sum(m,col)<=sum(m,l)*ideal_total);
    assert(sum(n,v)==sum(m,col));
    assert(sum(n,h)*game_total==sum(n,u)+sum(n,v));
}
}
