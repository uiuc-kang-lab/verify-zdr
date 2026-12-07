// The two-law finite sums, matrix capacities and original residual live in super.
use super::*;

verus! {
pub type Matrix=spec_fn(int,int)->nat;

pub open spec fn value(n:nat,m:nat,x:Flow,gain:Matrix)->nat {
    sum(n,|i:int|sum(m,|j:int|x(i,j)*gain(i,j)))
}
pub open spec fn valid_plan(n:nat,m:nat,x:Flow,s:Vector,d:Vector)->bool {
    &&& forall|i:int| 0<=i<n ==> #[trigger] row(m,x,i)<=s(i)
    &&& forall|j:int| 0<=j<m ==> #[trigger] col(n,x,j)<=d(j)
}
pub open spec fn dual(n:nat,m:nat,gain:Matrix,l:Vector,r:Vector)->bool {
    forall|i:int,j:int| 0<=i<n && 0<=j<m ==> #[trigger] gain(i,j)<=l(i)+r(j)
}
pub open spec fn price(n:nat,m:nat,s:Vector,d:Vector,l:Vector,r:Vector)->nat {
    sum(n,|i:int|s(i)*l(i))+sum(m,|j:int|d(j)*r(j))
}

/// Gains and probabilities may use independent common denominators. Multiplying
/// them out leaves unsigned integer ticket flows and scaled reward coefficients.
pub proof fn upper(n:nat,m:nat,x:Flow,s:Vector,d:Vector,gain:Matrix,l:Vector,r:Vector)
    requires valid_plan(n,m,x,s,d),dual(n,m,gain,l,r),
    ensures value(n,m,x,gain)<=price(n,m,s,d,l,r),
{
    let weighted:Flow=|i:int,j:int|x(i,j)*r(j);
    let left=|i:int|row(m,x,i)*l(i);
    let right=|i:int|row(m,weighted,i);
    let reward=|i:int|sum(m,|j:int|x(i,j)*gain(i,j));
    assert forall|i:int|0<=i<n implies #[trigger] reward(i)<=left(i)+right(i) by {
        let a=|j:int|x(i,j)*gain(i,j);
        let b=|j:int|x(i,j)*l(i);let c=|j:int|x(i,j)*r(j);
        assert forall|j:int|0<=j<m implies #[trigger] a(j)<=b(j)+c(j) by {
            assert(gain(i,j)<=l(i)+r(j));
            assert(x(i,j)*gain(i,j)<=x(i,j)*l(i)+x(i,j)*r(j)) by(nonlinear_arith)
                requires x(i,j)>=0,gain(i,j)<=l(i)+r(j);
        }
        less(m,a,|j:int|b(j)+c(j));add(m,b,c);
        scale(m,|j:int|x(i,j),l(i));assert(b =~= (|j:int|(|k:int|x(i,k))(j)*l(i)));
        assert(c =~= (|j:int|weighted(i,j)));
    }
    let lp=|i:int|s(i)*l(i);
    let rp=|j:int|d(j)*r(j);
    let columns=|j:int|col(n,weighted,j);
    assert forall|i:int|0<=i<n implies #[trigger] left(i)<=lp(i) by {
        assert(row(m,x,i)<=s(i));
        assert(row(m,x,i)*l(i)<=s(i)*l(i)) by(nonlinear_arith) requires row(m,x,i)<=s(i),l(i)>=0;
    }
    assert forall|j:int|0<=j<m implies #[trigger] columns(j)<=rp(j) by {
        scale(n,|i:int|x(i,j),r(j));
        assert((|i:int|weighted(i,j)) =~= (|i:int|(|k:int|x(k,j))(i)*r(j)));
        assert(col(n,x,j)<=d(j));
        assert(col(n,x,j)*r(j)<=d(j)*r(j)) by(nonlinear_arith) requires col(n,x,j)<=d(j),r(j)>=0;
    }
    less(n,reward,|i:int|left(i)+right(i));add(n,left,right);
    less(n,left,lp);less(m,columns,rp);transpose(n,m,weighted);
}

pub proof fn optimal(n:nat,m:nat,x:Flow,y:Flow,s:Vector,d:Vector,gain:Matrix,l:Vector,r:Vector)
    requires valid_plan(n,m,x,s,d),valid_plan(n,m,y,s,d),dual(n,m,gain,l,r),
        value(n,m,x,gain)==price(n,m,s,d,l,r),
    ensures value(n,m,y,gain)<=value(n,m,x,gain),
{upper(n,m,y,s,d,gain,l,r);}

/// Exact restoration of the original population's integer ticket bound after
/// an integral dilation of only the native marginal.
pub proof fn restore(errors:nat,scale_by:nat,scaled_upper:nat)
    requires scale_by>0,errors*scale_by<=scaled_upper,
    ensures errors<=scaled_upper/scale_by,
{
    let k=scale_by;let y=scaled_upper;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(y as int,k as int);
    if errors>y/k {
        assert(errors*k>=(y/k+1)*k) by(nonlinear_arith) requires errors>y/k,k>0;
        assert((y/k+1)*k==(y/k)*k+k) by(nonlinear_arith);
        assert(k*(y/k)==(y/k)*k) by(nonlinear_arith);
        assert(y%k<k);
    }
}

pub open spec fn amount(n:nat,m:nat,x:Flow)->nat {
    sum(n,|i:int|row(m,x,i))
}
pub open spec fn eligible_flow(ns:Seq<Native>,gs:Seq<Game>,x:Flow)->Flow {
    |i:int,j:int|if represented(ns[i],gs[j]) && !local(ns[i]) {x(i,j)} else {0}
}
pub open spec fn useful_mass(ns:Seq<Native>,gs:Seq<Game>,x:Flow)->nat {
    amount(ns.len(),gs.len(),eligible_flow(ns,gs,x))
}

/// D is a common grid denominator for this pair of public cohorts. The only
/// sampling premise fixes the full joint mass of each atom pair, including all
/// misses, to a product of the two marginal weights times the prior reservation.
pub proof fn conditional_reward(ns:Seq<Native>,gs:Seq<Game>,x:Flow,booked:nat,d:nat)
    requires d>0, forall|i:int,j:int|0<=i<ns.len() && 0<=j<gs.len() ==>
        d*#[trigger] x(i,j)==booked*(ns[i].weight*gs[j].weight),
    ensures d*useful_mass(ns,gs,x)==booked*useful_mass(ns,gs,|i:int,j:int|ns[i].weight*gs[j].weight),
{
    let n=ns.len();let m=gs.len();
    let raw:Flow=|i:int,j:int|ns[i].weight*gs[j].weight;
    let actual=eligible_flow(ns,gs,x);let products=eligible_flow(ns,gs,raw);
    let ar=|i:int|row(m,actual,i);let pr=|i:int|row(m,products,i);
    assert forall|i:int|0<=i<n implies #[trigger] ar(i)*d==pr(i)*booked by {
        let f=|j:int|actual(i,j);let g=|j:int|products(i,j);
        assert forall|j:int|0<=j<m implies #[trigger] f(j)*d==g(j)*booked by {
            assert(d*x(i,j)==booked*(ns[i].weight*gs[j].weight));
            assert(f(j)*d==d*f(j) && g(j)*booked==booked*g(j)) by(nonlinear_arith);
        }
        scale(m,f,d);scale(m,g,booked);equal(m,|j:int|f(j)*d,|j:int|g(j)*booked);
    }
    scale(n,ar,d);scale(n,pr,booked);equal(n,|i:int|ar(i)*d,|i:int|pr(i)*booked);
    assert(useful_mass(ns,gs,x)==sum(n,ar));
    assert(useful_mass(ns,gs,raw)==sum(n,pr));
    assert(d*sum(n,ar)==sum(n,ar)*d && booked*sum(n,pr)==sum(n,pr)*booked) by(nonlinear_arith);
}
}
