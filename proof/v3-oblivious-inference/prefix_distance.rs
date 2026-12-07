//! Exact increments of total variation as stopped joint histories are revealed.
use crate::{distance as d,history_distance as hd,joint as j};
use vstd::prelude::*;

verus! {
pub open spec fn group<V,W>(rows:hd::Bins<V>,key:spec_fn(V)->W)->hd::Bins<W>
    decreases rows.len(),
{
    if rows.len()==0 {Seq::empty()} else {
        let b=rows.last();
        hd::add(group(rows.drop_last(),key),key(b.view),b.left,b.right)
    }
}
proof fn grouped<V,W>(rows:hd::Bins<V>,key:spec_fn(V)->W,test:d::Test<W>)
    ensures ({
        let g=group(rows,key);let pick=|v:V| test(key(v));
        &&& d::distinct(g) && d::left_total(g)==d::left_total(rows) && d::right_total(g)==d::right_total(rows)
        &&& d::left_yes(g,test)==d::left_yes(rows,pick) && d::right_yes(g,test)==d::right_yes(rows,pick)
        &&& d::gap(g,test)==d::gap(rows,pick)
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.drop_last();let b=rows.last();
        grouped(p,key,test);
        hd::inserted(group(p,key),key(b.view),b.left,b.right,test);
    }
}

proof fn agree<V>(rows:hd::Bins<V>,a:d::Test<V>,b:d::Test<V>)
    requires forall|i:int| 0<=i<rows.len() ==> a((#[trigger] rows[i]).view)==b(rows[i].view),
    ensures d::left_yes(rows,a)==d::left_yes(rows,b),d::right_yes(rows,a)==d::right_yes(rows,b),
        d::gap(rows,a)==d::gap(rows,b),
    decreases rows.len(),
{
    if rows.len()>0 {
        assert(rows.last()==rows[rows.len()-1]);
        let p=rows.drop_last();
        assert forall|i:int| 0<=i<p.len() implies a((#[trigger] p[i]).view)==b(p[i].view)
            by {assert(p[i]==rows[i]);}
        agree(p,a,b);
    }
}

pub proof fn coarsen<V,F,K>(rows:hd::Bins<V>,fine:spec_fn(V)->F,coarse:spec_fn(V)->K,forget:spec_fn(F)->K)
    requires d::left_total(rows)>0,d::right_total(rows)>0,
        forall|i:int| 0<=i<rows.len() ==> forget(fine((#[trigger] rows[i]).view))==coarse(rows[i].view),
    ensures d::variation(group(rows,coarse))<=d::variation(group(rows,fine)),
{
    let c=group(rows,coarse);let f=group(rows,fine);
    let best=d::best(c);let lifted=|x:F| best(forget(x));
    grouped(rows,coarse,best);grouped(rows,fine,lifted);
    d::normalized_total_variation(c);d::normalized_total_variation(f);
    agree(rows,|x:V| best(coarse(x)),|x:V| lifted(fine(x)));
}

pub type Hist<P>=j::History<P>;
pub type PublicCut<P>=(Hist<P>,Option<(j::Bytes,P)>);
pub open spec fn prefix<P>(h:Hist<P>,n:nat)->Hist<P> {
    if n<h.len() {h.take(n as int)} else {h}
}
// None records that the next round did not occur. The prefix includes all
// earlier private rows, since an environment can act on them in later rounds.
pub open spec fn public_cut<P>(h:Hist<P>,n:nat)->PublicCut<P> {
    (prefix(h,n),if n<h.len() {Some((h[n as int].signal,h[n as int].public))} else {None})
}
pub open spec fn seen<P>(b:hd::Bins<Hist<P>>,n:nat)->real {
    d::variation(group(b,|h:Hist<P>| prefix(h,n)))
}
pub open spec fn public_seen<P>(b:hd::Bins<Hist<P>>,n:nat)->real {
    d::variation(group(b,|h:Hist<P>| public_cut(h,n)))
}

pub proof fn round<P>(b:hd::Bins<Hist<P>>,n:nat)
    requires d::left_total(b)>0,d::right_total(b)>0,
    ensures seen(b,n)<=public_seen(b,n)<=seen(b,n+1),
{
    coarsen(b,|h:Hist<P>| public_cut(h,n),|h:Hist<P>| prefix(h,n),|x:PublicCut<P>| x.0);
    let finer=|h:Hist<P>| prefix(h,n+1);let cut=|h:Hist<P>| public_cut(h,n);
    assert forall|i:int| 0<=i<b.len() implies cut(finer((#[trigger] b[i]).view))==cut(b[i].view) by {
        let h=b[i].view;
        if n+1<h.len() {
            assert(prefix(prefix(h,n+1),n) =~= prefix(h,n));
            assert(prefix(h,n+1)[n as int]==h[n as int]);
        }
    }
    coarsen(b,finer,cut,cut);
}

pub open spec fn charges<P>(b:hd::Bins<Hist<P>>,n:nat)->(real,real) decreases n {
    if n==0 {(0real,0real)} else {
        let k=(n-1) as nat;let p=charges(b,k);
        (p.0+public_seen(b,k)-seen(b,k),p.1+seen(b,n)-public_seen(b,k))
    }
}

proof fn constant<V>(b:hd::Bins<V>,value:bool)
    ensures d::left_yes(b,|_:V| value)==(if value {d::left_total(b)} else {0nat}),
        d::right_yes(b,|_:V| value)==(if value {d::right_total(b)} else {0nat}),
    decreases b.len(),
{if b.len()>0 {constant(b.drop_last(),value);}}

proof fn telescope<P>(b:hd::Bins<Hist<P>>,n:nat)
    requires d::left_total(b)>0,d::right_total(b)>0,
    ensures charges(b,n).0>=0real,charges(b,n).1>=0real,
        charges(b,n).0+charges(b,n).1==seen(b,n),
    decreases n,
{
    if n>0 {let k=(n-1) as nat;telescope(b,k);round(b,k);}
    else {
        let key=|h:Hist<P>| prefix(h,0);let g=group(b,key);let test=d::best(g);
        grouped(b,key,test);d::normalized_total_variation(g);
        let v=test(Seq::empty());
        assert forall|i:int| 0<=i<b.len() implies test(key((#[trigger] b[i]).view))==v by {
            assert(key(b[i].view) =~= Seq::empty());
        }
        agree(b,|h:Hist<P>| test(key(h)),|_:Hist<P>| v);constant(b,v);
        let l=d::left_total(b) as real;let r=d::right_total(b) as real;
        assert(l/l==1real && r/r==1real && 0real/l==0real && 0real/r==0real) by(nonlinear_arith)
            requires l>0real,r>0real;
    }
}

pub proof fn exact<P>(b:hd::Bins<Hist<P>>,n:nat)
    requires hd::qualified(b),forall|i:int| 0<=i<b.len() ==> (#[trigger] b[i]).view.len()<=n,
    ensures charges(b,n).0>=0real,charges(b,n).1>=0real,
        charges(b,n).0+charges(b,n).1==d::variation(b),
{
    telescope(b,n);
    let key=|h:Hist<P>| prefix(h,n);let g=group(b,key);
    let a=d::best(b);let c=d::best(g);
    grouped(b,key,a);grouped(b,key,c);
    agree(b,|h:Hist<P>| a(key(h)),a);agree(b,|h:Hist<P>| c(key(h)),c);
    d::normalized_total_variation(b);d::normalized_total_variation(g);
    assert(d::gap(g,a)<=d::variation(g) && d::gap(b,c)<=d::variation(b));
}
}

verus! {
pub open spec fn depth<P>(b:hd::Bins<Hist<P>>)->nat decreases b.len() {
    if b.len()==0 {0} else {
        let k=depth(b.drop_last());let n=b.last().view.len();if k>n {k} else {n}
    }
}
proof fn covers<P>(b:hd::Bins<Hist<P>>)
    ensures forall|i:int| 0<=i<b.len() ==> (#[trigger] b[i]).view.len()<=depth(b),
    decreases b.len(),
{
    if b.len()>0 {
        let p=b.drop_last();covers(p);
        assert forall|i:int| 0<=i<b.len() implies (#[trigger] b[i]).view.len()<=depth(b) by {
            if i<p.len() {assert(p[i]==b[i]);} else {assert(b[i]==b.last());}
        }
    }
}

pub proof fn original_laws<S,C,R,T,P,U,A>(left:j::World<S,C,P,U,A>,right:j::World<R,T,P,U,A>,
    ls:hd::Runs<S,C>,rs:hd::Runs<R,T>,env:j::Env<P,U>,host:j::Host<P,A>,test:d::Test<Hist<P>>)
    requires hd::total(ls)>0,hd::total(rs)>0,
    ensures ({
        let x=hd::history(left,env,host);let y=hd::history(right,env,host);
        let b=hd::collect(rs,y,hd::collect(ls,x,Seq::empty(),true),false);
        let c=charges(b,depth(b));
        let gap=|f:d::Test<Hist<P>>| d::arm_rate(hd::accepted(ls,x,f),hd::total(ls))
            -d::arm_rate(hd::accepted(rs,y,f),hd::total(rs));
        &&& c.0>=0real && c.1>=0real && c.0+c.1<=1real
        &&& -(c.0+c.1)<=gap(test)<=c.0+c.1
        &&& gap(d::best(b))==c.0+c.1
    }),
{
    let x=hd::history(left,env,host);let y=hd::history(right,env,host);
    let first=hd::collect(ls,x,Seq::empty(),true);
    let b=hd::collect(rs,y,first,false);
    hd::counted(ls,x,Seq::empty(),true,test);hd::counted(rs,y,first,false,test);
    hd::counted(ls,x,Seq::empty(),true,d::best(b));hd::counted(rs,y,first,false,d::best(b));
    covers(b);exact(b,depth(b));d::normalized_total_variation(b);
    assert(-d::variation(b)<=d::gap(b,test)<=d::variation(b));
}
}

use crate::adaptive_law as law;
verus! {
pub open spec fn meet(a:nat,b:nat)->nat {if a<=b {a} else {b}}
pub open spec fn matched<V>(rows:hd::Bins<V>,l:nat,r:nat)->nat {
    law::sum(rows,|b:d::Bin<V>| meet(b.left*r,b.right*l))
}
proof fn complement<V>(rows:hd::Bins<V>,l:nat,r:nat)
    ensures d::positive_mass(rows,l,r)+matched(rows,l,r)==r*d::left_total(rows),
    decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.drop_last();let b=rows.last();complement(p,l,r);
        assert(d::positive(d::signed_at(b,l,r))+meet(b.left*r,b.right*l)==b.left*r)
            by(nonlinear_arith) requires
            d::signed_at(b,l,r)==(b.left*r) as int-(b.right*l) as int,
            d::positive(d::signed_at(b,l,r))==(if d::signed_at(b,l,r)>0 {d::signed_at(b,l,r) as nat} else {0nat}),
            meet(b.left*r,b.right*l)==(if b.left*r<=b.right*l {b.left*r} else {b.right*l});
        assert(r*d::left_total(rows)==r*d::left_total(p)+b.left*r) by(nonlinear_arith)
            requires d::left_total(rows)==d::left_total(p)+b.left;
        assert(d::positive_mass(rows,l,r)==d::positive_mass(p,l,r)+d::positive(d::signed_at(b,l,r)));
        assert(matched(rows,l,r)==matched(p,l,r)+meet(b.left*r,b.right*l));
    } else {assert(r*0nat==0) by(nonlinear_arith);}
}

pub proof fn overlap<V>(rows:hd::Bins<V>)
    requires d::left_total(rows)>0,d::right_total(rows)>0,
    ensures d::variation(rows)+d::arm_rate(matched(rows,d::left_total(rows),d::right_total(rows)),
        d::denominator(rows))==1real,
{
    let l=d::left_total(rows);let r=d::right_total(rows);
    complement(rows,l,r);
    let den=d::denominator(rows);
    assert(l*r==r*l && l*r>0) by(nonlinear_arith) requires l>0,r>0;
    let a=d::numerator(rows) as real;let m=matched(rows,l,r) as real;let k=den as real;
    assert(a/k+m/k==1real) by(nonlinear_arith) requires a+m==k,k>0real;
}

// Separate public and private fractional retention bounds for each round.
// These constrain normalized common mass and permit unequal arm totals.
pub open spec fn retained(factors:Seq<(real,real)>)->real decreases factors.len() {
    if factors.len()==0 {1real} else {
        retained(factors.drop_last())*factors.last().0*factors.last().1
    }
}
pub proof fn product<P>(b:hd::Bins<Hist<P>>,factors:Seq<(real,real)>)
    requires hd::qualified(b),
        forall|i:int| 0<=i<factors.len() ==> ({
            let f=#[trigger] factors[i];let k=i as nat;
            &&& 0real<=f.0<=1real && 0real<=f.1<=1real
            &&& (1real-seen(b,k))*f.0<=1real-public_seen(b,k)
            &&& (1real-public_seen(b,k))*f.1<=1real-seen(b,k+1)
        }),
    ensures 0real<=retained(factors)<=1real-seen(b,factors.len()),
    decreases factors.len(),
{
    if factors.len()==0 {telescope(b,0);}
    else {
        let p=factors.drop_last();let f=factors.last();let k=p.len();
        assert(f==factors[k as int]);
        assert forall|i:int| 0<=i<p.len() implies ({
            let a=#[trigger] p[i];let n=i as nat;
            &&& 0real<=a.0<=1real && 0real<=a.1<=1real
            &&& (1real-seen(b,n))*a.0<=1real-public_seen(b,n)
            &&& (1real-public_seen(b,n))*a.1<=1real-seen(b,n+1)
        }) by {assert(p[i]==factors[i]);}
        product(b,p);
        let z=retained(p);let a=1real-seen(b,k);let u=1real-public_seen(b,k);let v=1real-seen(b,k+1);
        assert(0real<=z*f.0*f.1<=v) by(nonlinear_arith)
            requires 0real<=z<=a,0real<=f.0,0real<=f.1,a*f.0<=u,u*f.1<=v;
    }
}
}

verus! {
pub open spec fn children<V>(b:hd::Bins<V>,a:nat,c:nat,l:nat,r:nat)->nat {
    law::sum(b,|v:d::Bin<V>| meet(a*(v.left*r),c*(v.right*l)))
}
proof fn scale<V>(b:hd::Bins<V>,a:nat,c:nat,l:nat,r:nat)
    ensures ({
        let x=children(b,a,c,l,r);
        &&& meet(a,c)*matched(b,l,r)<=x
        &&& x<=a*(d::left_total(b)*r) && x<=c*(d::right_total(b)*l)
        &&& a==c ==> x==a*matched(b,l,r)
    }),
    decreases b.len(),
{
    if b.len()>0 {
        let p=b.drop_last();let v=b.last();
        scale(p,a,c,l,r);
        let x=v.left*r;let y=v.right*l;
        let m=meet(a*x,c*y);
        assert(meet(a,c)*meet(x,y)<=m && (a==c ==> m==a*meet(x,y))) by(nonlinear_arith)
            requires meet(a,c)==(if a<=c {a} else {c}),meet(x,y)==(if x<=y {x} else {y}),
                m==(if a*x<=c*y {a*x} else {c*y});
        assert(children(b,a,c,l,r)==children(p,a,c,l,r)+m);
        assert(matched(b,l,r)==matched(p,l,r)+meet(x,y));
        assert(meet(a,c)*matched(b,l,r)==meet(a,c)*matched(p,l,r)+meet(a,c)*meet(x,y))
            by(nonlinear_arith) requires matched(b,l,r)==matched(p,l,r)+meet(x,y);
        assert(a*(d::left_total(b)*r)==a*(d::left_total(p)*r)+a*x &&
            c*(d::right_total(b)*l)==c*(d::right_total(p)*l)+c*y) by(nonlinear_arith)
            requires d::left_total(b)==d::left_total(p)+v.left,d::right_total(b)==d::right_total(p)+v.right,
                x==v.left*r,y==v.right*l;
    } else {assert(a*0nat==0 && c*0nat==0 && meet(a,c)*0nat==0 && 0nat*r==0 && 0nat*l==0)
        by(nonlinear_arith);}
}

// a and c are the two masses of a common observed parent prefix in a
// shared unit. Each child row carries that arm's conditional next mass.
pub proof fn parent_loss<V>(b:hd::Bins<V>,a:nat,c:nat)
    requires d::left_total(b)>0,d::right_total(b)>0,
    ensures ({
        let l=d::left_total(b);let r=d::right_total(b);
        let before=meet(a,c)*d::denominator(b);let after=children(b,a,c,l,r);
        &&& after<=before
        &&& before-after<=meet(a,c)*d::numerator(b)
        &&& a==c ==> before-after==a*d::numerator(b)
    }),
{
    let l=d::left_total(b);let r=d::right_total(b);
    complement(b,l,r);scale(b,a,c,l,r);
    assert(r*l==l*r) by(nonlinear_arith);
    assert(meet(a,c)*(l*r)==meet(a,c)*d::numerator(b)+meet(a,c)*matched(b,l,r)) by(nonlinear_arith)
        requires d::numerator(b)+matched(b,l,r)==l*r;
}
}

verus! {
// Four joint masses for one reached public prefix and its one-bit split.
// Use a common unit (cross-multiply each arm by the other's total if needed).
pub struct CutMass {pub l0:nat,pub r0:nat,pub l1:nat,pub r1:nat}

pub open spec fn bit_loss(m:CutMass)->nat {
    let zeros=d::positive(m.l0 as int-m.r0 as int);
    let ones=d::positive(m.r1 as int-m.l1 as int);
    let other_zeros=d::positive(m.r0 as int-m.l0 as int);
    let other_ones=d::positive(m.l1 as int-m.r1 as int);
    meet(zeros,ones)+meet(other_zeros,other_ones)
}

pub proof fn bit_prefix_loss(m:CutMass)
    ensures ({
        let before=meet(m.l0+m.l1,m.r0+m.r1);
        let after=meet(m.l0,m.r0)+meet(m.l1,m.r1);
        let loss=bit_loss(m);
        &&& before==after+loss
        &&& loss<=if m.l0>m.r0 {m.l0} else {m.r0}
        &&& loss<=if m.l1>m.r1 {m.l1} else {m.r1}
        &&& m.l0+m.l1==m.r0+m.r1 ==>
            loss==d::positive(m.l1 as int-m.r1 as int)+d::positive(m.r1 as int-m.l1 as int)
    }),
{}

pub proof fn bit_prefixes(rows:Seq<CutMass>)
    ensures law::sum(rows,|m:CutMass| meet(m.l0+m.l1,m.r0+m.r1)) ==
        law::sum(rows,|m:CutMass| meet(m.l0,m.r0)+meet(m.l1,m.r1))+
        law::sum(rows,|m:CutMass| bit_loss(m)),
    decreases rows.len(),
{
    if rows.len()>0 {
        bit_prefixes(rows.drop_last());
        bit_prefix_loss(rows.last());
    }
}
}

verus! {
// Other observations H can include the prefix, public cutoff, later adaptive
// actions and addressed deliveries. None means the notification was absent
// at this stop. The target is available in this view in both arms.
pub type TimedNotification<H> = (H,nat,Option<(bool,nat)>);

pub open spec fn arrival_from_target<H>(v:TimedNotification<H>)->TimedNotification<H> {
    (v.0,v.1,match v.2 {Some((b,lag))=>Some((b,v.1+lag)),None=>None})
}
pub open spec fn lag_from_arrival<H>(v:TimedNotification<H>)->TimedNotification<H> {
    (v.0,v.1,match v.2 {Some((b,t))=>Some((b,(t-v.1) as nat)),None=>None})
}

// Changing coordinates preserves exact statistical distance even when the
// lag, bit, target and all other observations are dependent. Hiding the
// target can only decrease the resulting distance.
pub proof fn notification_coordinates<V,H>(rows:hd::Bins<V>,lag:spec_fn(V)->TimedNotification<H>)
    requires d::left_total(rows)>0,d::right_total(rows)>0,
    ensures ({
        let arrival=|v:V| arrival_from_target(lag(v));
        let hidden=|v:V| (arrival(v).0,arrival(v).2);
        &&& d::variation(group(rows,arrival))==d::variation(group(rows,lag))
        &&& d::variation(group(rows,hidden))<=d::variation(group(rows,lag))
    }),
{
    let arrival=|v:V| arrival_from_target(lag(v));
    coarsen(rows,lag,arrival,|v:TimedNotification<H>| arrival_from_target(v));
    coarsen(rows,arrival,lag,|v:TimedNotification<H>| lag_from_arrival(v));
    coarsen(rows,arrival,|v:V| (arrival(v).0,arrival(v).2),|v:TimedNotification<H>| (v.0,v.2));
}
}
