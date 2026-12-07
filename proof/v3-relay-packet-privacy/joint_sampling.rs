//! A constructive sufficient sampling law, retaining early stops and repeated rows.
use super::*;
use v3_packet::{comparison as c,finite as f,split_law as s};
verus! {
pub open spec fn row<X>(m:nat,h:spec_fn(nat)->X)->prob::Law<X> {
    Seq::new(m,|i:int|(h(i as nat),1nat))
}
proof fn row_sum<X>(m:nat,h:spec_fn(nat)->X,v:spec_fn(X)->nat)
    ensures prob::expectation(row(m,h),v)==f::sum(m,|j:nat|v(h(j))),
        prob::weight(row(m,h))==m,decreases m,
{
    reveal_with_fuel(prob::expectation,2);
    let z=|j:nat|v(h(j));
    if m>0 {
        let p=(m-1) as nat;row_sum(p,h,v);
        assert(row(m,h).drop_last() =~= row(p,h));
        assert(row(m,h).last()==(h(p),1nat));
        assert(f::sum(m,z)==f::sum(p,z)+z(p));
        let values=row(m,h);
        assert(values.len()==m && values.len()>0);
        assert(prob::expectation(values,v)==prob::expectation(values.drop_last(),v)+values.last().1*v(values.last().0));
        assert(prob::expectation(values.drop_last(),v)==prob::expectation(row(p,h),v));
        assert(values.last().1==1 && values.last().0==h(p));
        assert(values.last().1*v(values.last().0)==v(h(p))) by(nonlinear_arith)
            requires values.last().1==1,v(values.last().0)==v(h(p));
        assert(prob::expectation(row(p,h),v)==f::sum(p,z));
    } else {
        assert(f::sum(m,z)==0 && prob::expectation(row(m,h),v)==0);
    }
}
pub open spec fn grid<X>(n:nat,m:nat,draw:spec_fn(nat,nat)->X)->prob::Law<X> decreases n {
    if n==0 {seq![]} else {
        let p=(n-1) as nat;grid(p,m,draw)+row(m,|j:nat|draw(p,j))
    }
}
proof fn join<X>(a:prob::Law<X>,b:prob::Law<X>,v:spec_fn(X)->nat)
    ensures prob::expectation(a+b,v)==prob::expectation(a,v)+prob::expectation(b,v),
        prob::weight(a+b)==prob::weight(a)+prob::weight(b),decreases b.len(),
{
    if b.len()==0 {assert(a+b =~= a);}else{
        assert((a+b).drop_last() =~= a+b.drop_last());join(a,b.drop_last(),v);
    }
}
pub proof fn distribution<X>(n:nat,m:nat,draw:spec_fn(nat,nat)->X,v:spec_fn(X)->nat)
    ensures prob::expectation(grid(n,m,draw),v)==f::sum(n,|i:nat|f::sum(m,|j:nat|v(draw(i,j)))),
        prob::weight(grid(n,m,draw))==n*m,decreases n,
{
    if n>0 {
        let p=(n-1) as nat;let h=|j:nat|draw(p,j);
        distribution(p,m,draw,v);row_sum(m,h,v);join(grid(p,m,draw),row(m,h),v);
        assert(n*m==p*m+m) by(nonlinear_arith) requires n==p+1;
        assert((|j:nat|v(h(j))) =~= (|j:nat|v(draw(p,j))));
    } else {assert(n*m==0) by(nonlinear_arith) requires n==0;}
}
pub proof fn independent<L,U,A,S,C>(o:Observer<L,U,A>,side:Side<S,C,U,A>)
    requires side.law==grid(s::width(),s::width(),side.draw),
    ensures sampling(o,side)==0,
{
    hide(j::run);hide(converted);hide(s::width);hide(c::real_scale);
    let n=s::width();let d=c::real_scale();let draw=side.draw;
    let v=|z:(S,Seq<C>)|rec::score(side.world,side.charge,o.step,o.env,o.host,o.test,o.ledger,z).1;
    distribution(n,n,draw,v);
    let native=|i:nat,j:nat|v(draw(i,j));
    let pay=|i:nat,j:nat|t::vote((o.test)(converted(o.step,o.ledger,o.host,raw(o,side,draw(i,j)))));
    assert(native =~= pay);
    let inner=|i:nat|f::sum(n,|j:nat|v(draw(i,j)));
    let modeled=|i:nat|f::sum(n,|j:nat|pay(i,j));
    assert forall|i:nat| #[trigger] inner(i)==modeled(i) by {
        assert((|j:nat|v(draw(i,j))) =~= (|j:nat|pay(i,j)));
    }
    assert(inner =~= modeled);
    let votes=f::sum(n,inner);
    let score=|z:(S,Seq<C>)|rec::score(side.world,side.charge,o.step,o.env,o.host,o.test,o.ledger,z);
    assert(v =~= (|z:(S,Seq<C>)|score(z).1));
    assert(tally(o,side).1==prob::expectation(side.law,v));
    assert(prob::expectation(side.law,v)==votes);
    assert(sampled(o,side)==split::mass(pay));
    assert(split::mass(pay)==d*f::sum(n,modeled));
    assert((d*n*n)*votes==(n*n)*(d*votes)) by(nonlinear_arith);
}
}
