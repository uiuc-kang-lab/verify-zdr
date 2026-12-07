//! Exact timestamp of the single readiness datagram, for a fixed public prefix
//! and emitted bit. Each bucket is one observable timestamp in the public window.
use vstd::prelude::*;

verus! {
pub open spec fn mass(rows: Seq<nat>) -> nat decreases rows.len() {
    if rows.len() == 0 { 0 } else { mass(rows.drop_last()) + rows.last() }
}

pub open spec fn accepted(rows: Seq<nat>, test: spec_fn(nat)->bool) -> nat decreases rows.len() {
    if rows.len() == 0 { 0 } else {
        accepted(rows.drop_last(), test) + if test((rows.len()-1) as nat) { rows.last() } else { 0 }
    }
}

pub open spec fn votes(k: nat, test: spec_fn(nat)->bool) -> nat decreases k {
    if k == 0 { 0 } else {
        votes((k-1) as nat, test) + if test((k-1) as nat) { 1nat } else { 0nat }
    }
}

proof fn support(rows: Seq<nat>, test: spec_fn(nat)->bool)
    ensures accepted(rows,test) <= mass(rows), votes(rows.len(),test) <= rows.len(),
        votes(rows.len(),test) == 0 ==> accepted(rows,test) == 0,
        votes(rows.len(),test) == rows.len() ==> accepted(rows,test) == mass(rows),
    decreases rows.len(),
{
    if rows.len()>0 { support(rows.drop_last(),test); }
}

// Compare any in-window law with an independently uniform simulated timestamp.
// Both sides can include the given timestamp and bit in any downstream test.
pub proof fn uniform_bound(rows: Seq<nat>, test: spec_fn(nat)->bool)
    requires rows.len()>0, mass(rows)>0,
    ensures ({
        let k = rows.len();
        let n = mass(rows);
        let actual = k*accepted(rows,test);
        let ideal = n*votes(k,test);
        &&& actual <= ideal + (k-1)*n
        &&& ideal <= actual + (k-1)*n
    })
{
    support(rows,test);
    let k=rows.len();
    let v=votes(k,test);
    let yes=accepted(rows,test);
    let n=mass(rows);
    if v==0 || v==k {
        assert(k*yes==n*v) by(nonlinear_arith)
            requires (v==0 && yes==0) || (v==k && yes==n);
    } else {
        assert(k*yes<=n*v+(k-1)*n && n*v<=k*yes+(k-1)*n) by(nonlinear_arith)
            requires 1<=v<k, 0<=yes<=n;
    }
}

// A finite captured run may have more timestamp values outside the public
// window, or no notification at all. Keep their accepted mass in the test.
pub proof fn with_misses(rows: Seq<nat>, outside: nat, outside_yes: nat, test: spec_fn(nat)->bool)
    requires rows.len()>0, mass(rows)+outside>0, outside_yes<=outside,
    ensures ({
        let k=rows.len();
        let total=mass(rows)+outside;
        let actual=k*(accepted(rows,test)+outside_yes);
        let ideal=total*votes(k,test);
        let miss=(k*outside) as int;
        let floor=(k-1)*total;
        let budget=if miss>floor {miss} else {floor};
        &&& actual<=ideal+budget && ideal<=actual+budget
    })
{
    support(rows,test);
    let k=rows.len();
    let total=mass(rows)+outside;
    let yes=accepted(rows,test)+outside_yes;
    let v=votes(k,test);
    if v==0 || v==k {
        assert(k*yes<=total*v+k*outside && total*v<=k*yes+k*outside) by(nonlinear_arith)
            requires (v==0 && yes<=outside) || (v==k && yes<=total<=yes+outside);
    } else {
        assert(k*yes<=total*v+(k-1)*total && total*v<=k*yes+(k-1)*total) by(nonlinear_arith)
            requires 1<=v<k, 0<=yes<=total;
    }
}

// A certified common subdistribution can account for part of the clock law.
pub open spec fn plus(left: Seq<nat>, right: Seq<nat>) -> Seq<nat> {
    Seq::new(left.len(), |i:int| left[i]+right[i])
}

proof fn added(left: Seq<nat>, right: Seq<nat>, test: spec_fn(nat)->bool)
    requires left.len()==right.len(),
    ensures mass(plus(left,right))==mass(left)+mass(right),
        accepted(plus(left,right),test)==accepted(left,test)+accepted(right,test),
    decreases left.len(),
{
    if left.len()>0 {
        let l=left.drop_last();
        let r=right.drop_last();
        assert(plus(left,right).drop_last() =~= plus(l,r));
        added(l,r,test);
    }
}

pub proof fn shared_component(common: Seq<nat>, residual: Seq<nat>, test: spec_fn(nat)->bool)
    requires common.len()==residual.len()>0,
    ensures ({
        let k=common.len();
        let actual=k*accepted(plus(common,residual),test);
        let ideal=k*accepted(common,test)+mass(residual)*votes(k,test);
        let budget=(k-1)*mass(residual);
        &&& actual<=ideal+budget && ideal<=actual+budget
    })
{
    added(common,residual,test);
    if mass(residual)>0 { uniform_bound(residual,test); } else { support(residual,test); }
    let k=common.len();
    let x=accepted(common,test);
    let y=accepted(residual,test);
    assert(k*(x+y)==k*x+k*y) by(nonlinear_arith);
}

}

verus! {
// A rejected draw consumes simulator randomness only. The simulator retries
// before producing its single visible datagram timestamp.
pub fn timestamp(lo: u64, hi: u64, word: u64) -> (out: Option<u64>)
    requires lo<=hi,
    ensures out.is_some() ==> lo<=out.unwrap()<=hi,
        hi-lo == u64::MAX ==> out==Some(word),
        hi-lo < u64::MAX ==> ({
            let width=hi-lo+1;
            let limit=u64::MAX as int - u64::MAX as int % width;
            out == if word<limit {Some((lo+(word as int)%width) as u64)} else {None}
        })
{
    if hi-lo==u64::MAX { return Some(word); }
    let width=hi-lo+1;
    let limit=u64::MAX-u64::MAX%width;
    if word<limit { Some(lo+word%width) } else { None }
}

// The successful words are a rectangle of equally many complete rows per
// timestamp. This bijection also gives a positive probability of success.
pub proof fn uniform_draw(width: int, offset: int, row: int, word: int)
    requires 1<=width<=u64::MAX, 0<=offset<width, 0<=row<(u64::MAX as int)/width,
        0<=word<u64::MAX as int - u64::MAX as int % width,
    ensures ({
        let encoded=row*width+offset;
        &&& 0<=encoded<u64::MAX as int-u64::MAX as int%width
        &&& encoded/width==row && encoded%width==offset
        &&& 0<=word/width<(u64::MAX as int)/width
        &&& (word/width)*width+word%width==word
    })
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(u64::MAX as int,width);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(word,width);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(row*width+offset,width,row,offset);
    let maximum=u64::MAX as int;
    assert((word/width)*width==width*(word/width)) by(nonlinear_arith);
    assert((maximum/width)*width==width*(maximum/width)) by(nonlinear_arith);
    assert(row*width+offset<maximum-maximum%width) by(nonlinear_arith)
        requires row<maximum/width, maximum==(maximum/width)*width+maximum%width,
            0<=offset<width;
    assert(word/width<maximum/width) by(nonlinear_arith)
        requires word<maximum-maximum%width, maximum==(maximum/width)*width+maximum%width,
            word==(word/width)*width+word%width, 0<=word%width<width;
}
}

verus! {
// Compare a competing simulator of any finite denominator to the certified
// per-bucket mass. Signed differences allow it to undersample a common bucket.
pub open spec fn difference(ideal: Seq<nat>, common: Seq<nat>, i: int, n: nat, m: nat) -> int {
    n*ideal[i]-m*common[i]
}

proof fn least_excess(ideal: Seq<nat>, common: Seq<nat>, n: nat, m: nat) -> (i:nat)
    requires ideal.len()==common.len()>0,
    ensures i<ideal.len(), ideal.len()*difference(ideal,common,i as int,n,m)
        <= n*mass(ideal)-m*mass(common),
    decreases ideal.len(),
{
    let k=ideal.len();
    let ip=ideal.drop_last();
    let cp=common.drop_last();
    let y=difference(ideal,common,k-1,n,m);
    let prev=n*mass(ip)-m*mass(cp);
    assert(n*mass(ideal)-m*mass(common)==prev+y) by(nonlinear_arith)
        requires mass(ideal)==mass(ip)+ideal.last(), mass(common)==mass(cp)+common.last(),
            y==n*ideal.last()-m*common.last(), prev==n*mass(ip)-m*mass(cp);
    if k==1 {
        assert(mass(ip)==0 && mass(cp)==0);
        0
    } else {
        let j=least_excess(ip,cp,n,m);
        let x=difference(ideal,common,j as int,n,m);
        assert(difference(ip,cp,j as int,n,m)==x);
        if x<=y {
            assert(k*x<=prev+y) by(nonlinear_arith) requires (k-1)*x<=prev,x<=y;
            j
        } else {
            assert(k*y<=prev+y) by(nonlinear_arith) requires (k-1)*x<=prev,y<x,k>=1;
            (k-1) as nat
        }
    }
}

// A real law can place all remaining mass in the selected bucket. Testing
// precisely that timestamp attains the matching worst-case lower bound.
pub proof fn shared_witness(ideal: Seq<nat>, common: Seq<nat>, n: nat, m: nat) -> (i:nat)
    requires ideal.len()==common.len()>0, n>0, m>0, mass(common)<=n, mass(ideal)<=m,
    ensures i<ideal.len(), ideal.len()*(m*(common[i as int]+n-mass(common))-n*ideal[i as int])
        >= (ideal.len()-1)*m*(n-mass(common)),
{
    let i=least_excess(ideal,common,n,m);
    let k=ideal.len();
    let x=ideal[i as int];
    let c=common[i as int];
    let base=mass(common);
    assert(k*(m*(c+n-base)-n*x)>=(k-1)*m*(n-base)) by(nonlinear_arith)
        requires k*(n*x-m*c)<=n*mass(ideal)-m*base, mass(ideal)<=m, n>=0;
    i
}
}

verus! {
// Evaluate the final observer test after a public continuation selected by a
// fresh coin. It can depend on the timestamp, disclosed bit and prior history.
pub open spec fn after(rows: Seq<nat>, seed_count: nat, accept: spec_fn(nat,nat)->bool) -> nat
    decreases seed_count,
{
    if seed_count==0 { 0 } else { after(rows,(seed_count-1) as nat,accept)
        +accepted(rows,|time:nat| accept((seed_count-1) as nat,time)) }
}

pub open spec fn uniform_after(k: nat, seed_count: nat, accept: spec_fn(nat,nat)->bool) -> nat
    decreases seed_count,
{
    if seed_count==0 { 0 } else { uniform_after(k,(seed_count-1) as nat,accept)
        +votes(k,|time:nat| accept((seed_count-1) as nat,time)) }
}

pub proof fn continued(common: Seq<nat>, residual: Seq<nat>, seeds: nat, accept: spec_fn(nat,nat)->bool)
    requires common.len()==residual.len()>0,
    ensures ({
        let k=common.len();
        let actual=k*after(plus(common,residual),seeds,accept);
        let ideal=k*after(common,seeds,accept)+mass(residual)*uniform_after(k,seeds,accept);
        let budget=seeds*(k-1)*mass(residual);
        &&& actual<=ideal+budget && ideal<=actual+budget
    })
    decreases seeds,
{
    if seeds>0 {
        let prev=(seeds-1) as nat;
        continued(common,residual,prev,accept);
        let test=|time:nat| accept(prev,time);
        shared_component(common,residual,test);
        let k=common.len();
        let n=mass(residual);
        let rows=plus(common,residual);
        let a=k*after(rows,prev,accept);
        let b=k*after(common,prev,accept)+n*uniform_after(k,prev,accept);
        let c=k*accepted(rows,test);
        let d=k*accepted(common,test)+n*votes(k,test);
        assert(k*after(rows,seeds,accept)==a+c) by(nonlinear_arith)
            requires after(rows,seeds,accept)==after(rows,prev,accept)+accepted(rows,test),
                a==k*after(rows,prev,accept),c==k*accepted(rows,test);
        assert(k*after(common,seeds,accept)+n*uniform_after(k,seeds,accept)==b+d) by(nonlinear_arith)
            requires after(common,seeds,accept)==after(common,prev,accept)+accepted(common,test),
                uniform_after(k,seeds,accept)==uniform_after(k,prev,accept)+votes(k,test),
                b==k*after(common,prev,accept)+n*uniform_after(k,prev,accept),
                d==k*accepted(common,test)+n*votes(k,test);
        assert(a<=b+prev*(k-1)*n && b<=a+prev*(k-1)*n);
        assert(c<=d+(k-1)*n && d<=c+(k-1)*n);
        assert(seeds*(k-1)*n==prev*(k-1)*n+(k-1)*n) by(nonlinear_arith) requires seeds==prev+1;
        assert(a+c<=b+d+seeds*(k-1)*n && b+d<=a+c+seeds*(k-1)*n);
    } else {
        assert(after(plus(common,residual),seeds,accept)==0);
        assert(after(common,seeds,accept)==0);
        assert(uniform_after(common.len(),seeds,accept)==0);
        assert(seeds*(common.len()-1)*mass(residual)==0) by(nonlinear_arith) requires seeds==0;
    }
}
}
