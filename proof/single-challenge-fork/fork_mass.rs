use vstd::prelude::*;

verus! {

pub struct Ticket { pub nonce:[u8;32], pub slot:Option<nat>, pub weight:nat }
pub type Rows = Seq<Ticket>;

// Each candidate ticket selects at most one prior raw message. An absent slot
// includes stopped, rejected and uncredited successful continuations.
pub open spec fn count(r:Rows,i:nat)->nat decreases r.len() {
    if r.len()==0 {0} else {
        count(r.drop_last(),i) + if r.last().slot==Some(i) {r.last().weight} else {0}
    }
}
pub open spec fn nonce_mass(r:Rows,n:[u8;32])->nat decreases r.len() {
    if r.len()==0 {0} else {
        nonce_mass(r.drop_last(),n) + if r.last().slot.is_some() && r.last().nonce==n {r.last().weight} else {0}
    }
}
pub open spec fn different(r:Rows,i:nat,n:[u8;32])->nat decreases r.len() {
    if r.len()==0 {0} else {
        different(r.drop_last(),i,n) +
            if r.last().slot==Some(i) && r.last().nonce!=n {r.last().weight} else {0}
    }
}
pub open spec fn pair_at(left:Rows,right:Rows,i:nat)->nat decreases left.len() {
    if left.len()==0 {0} else {
        pair_at(left.drop_last(),right,i) + if left.last().slot==Some(i) {
            left.last().weight * different(right,i,left.last().nonce)
        } else {0}
    }
}
pub open spec fn covered(r:Rows,m:nat)->nat decreases m {
    if m==0 {0} else {covered(r,(m-1) as nat)+count(r,(m-1) as nat)}
}
pub open spec fn comparisons(r:Rows,m:nat)->nat decreases m {
    if m==0 {0} else {comparisons(r,(m-1) as nat)+pair_at(r,r,(m-1) as nat)}
}
pub open spec fn squares(r:Rows,m:nat)->nat decreases m {
    if m==0 {0} else {let p=count(r,(m-1) as nat); squares(r,(m-1) as nat)+p*p}
}

proof fn remove_equal(right:Rows,i:nat,n:[u8;32])
    ensures count(right,i) <= different(right,i,n)+nonce_mass(right,n),
    decreases right.len(),
{ if right.len()>0 {remove_equal(right.drop_last(),i,n);} }

pub open spec fn concentrated(r:Rows,cap:nat)->bool {
    forall|n:[u8;32]| #[trigger] nonce_mass(r,n)<=cap
}

proof fn pair_bound(left:Rows,right:Rows,i:nat,cap:nat)
    requires concentrated(right,cap),
    ensures count(left,i)*count(right,i) <= pair_at(left,right,i)+cap*count(left,i),
    decreases left.len(),
{
    if left.len()>0 {
        let old=left.drop_last();let t=left.last();
        pair_bound(old,right,i,cap);
        if t.slot==Some(i) {
            remove_equal(right,i,t.nonce);
            assert(nonce_mass(right,t.nonce)<=cap);
            let w=t.weight;let p=count(old,i);let q=count(right,i);let u=different(right,i,t.nonce);
            assert(w*q <= w*u+cap*w) by(nonlinear_arith) requires q<=u+cap;
            assert((p+w)*q==p*q+w*q && cap*(p+w)==cap*p+cap*w) by(nonlinear_arith);
            assert(count(left,i)==p+w && pair_at(left,right,i)==pair_at(old,right,i)+w*u);
        } else {
            assert(count(left,i)==count(old,i) && pair_at(left,right,i)==pair_at(old,right,i));
        }
    } else {assert(count(left,i)==0);}
}

proof fn square_budget(r:Rows,m:nat,cap:nat)
    requires concentrated(r,cap),
    ensures squares(r,m)<=comparisons(r,m)+cap*covered(r,m),
    decreases m,
{
    if m>0 {
        let i=(m-1) as nat;square_budget(r,i,cap);pair_bound(r,r,i,cap);
        let a=covered(r,i);let p=count(r,i);
        assert(cap*(a+p)==cap*a+cap*p) by(nonlinear_arith);
    }
}

// Tangent inequality for any weighted vector of nonnegative counts.
pub proof fn tangent(scale:nat,target:nat,p:nat)
    ensures 2*scale*target*p <= scale*scale*(p*p)+target*target,
{
    let d:int=scale*p-target;
    assert(d*d>=0) by(nonlinear_arith);
    assert(2*scale*target*p+d*d==scale*scale*(p*p)+target*target) by(nonlinear_arith) requires d==scale*p-target;
}

proof fn sum_tangent(r:Rows,m:nat,scale:nat,target:nat)
    ensures 2*scale*target*covered(r,m) <= scale*scale*squares(r,m)+m*(target*target),
    decreases m,
{
    if m>0 {
        let i=(m-1) as nat;let p=count(r,i);let a=covered(r,i);let ss=squares(r,i);
        sum_tangent(r,i,scale,target);tangent(scale,target,p);
        assert(covered(r,m)==a+p && squares(r,m)==ss+p*p && m==i+1);
        assert(2*scale*target*(a+p)==2*scale*target*a+2*scale*target*p
            && scale*scale*(ss+p*p)+(i+1)*(target*target)
              ==scale*scale*ss+i*(target*target)+scale*scale*(p*p)+target*target) by(nonlinear_arith);
    } else {
        assert(covered(r,m)==0 && squares(r,m)==0);
    }
}

// One prefix and two independent continuations. Rows may have arbitrary
// multiplicities; the two run ticket weights multiply inside pair_at.
pub proof fn fork_bound(r:Rows,m:nat,cap:nat)
    requires concentrated(r,cap),
    ensures covered(r,m)*covered(r,m) <= m*(cap*covered(r,m)+comparisons(r,m)),
{
    let k=covered(r,m);let ss=squares(r,m);let f=comparisons(r,m);
    if m>0 {
        sum_tangent(r,m,m,k);square_budget(r,m,cap);
        assert(k*k<=m*ss) by(nonlinear_arith)
            requires m>0, 2*m*k*k<=m*m*ss+m*(k*k);
        assert(m*ss<=m*(cap*k+f)) by(nonlinear_arith) requires ss<=f+cap*k;
    }
}

// A common public setup can itself be random. Branch i has prefix weight
// w_i and a common continuation ticket denominator D; independent draws are
// conditional on that one prefix. Zero-weight branches cost nothing.
pub struct Branch {pub prefix_weight:nat,pub continuations:Rows}
pub type Forest = Seq<Branch>;
pub open spec fn outer(a:Forest)->nat decreases a.len() {
    if a.len()==0 {0} else {outer(a.drop_last())+a.last().prefix_weight}
}
pub open spec fn credited(a:Forest,m:nat)->nat decreases a.len() {
    if a.len()==0 {0} else {credited(a.drop_last(),m)+a.last().prefix_weight*covered(a.last().continuations,m)}
}
pub open spec fn alarms(a:Forest,m:nat)->nat decreases a.len() {
    if a.len()==0 {0} else {alarms(a.drop_last(),m)+a.last().prefix_weight*comparisons(a.last().continuations,m)}
}
pub open spec fn spread(a:Forest,cap:nat)->bool {
    forall|i:int| 0<=i<a.len() && (#[trigger]a[i]).prefix_weight>0 ==> concentrated(a[i].continuations,cap)
}

proof fn times(k:nat,a:nat,b:nat)
    requires a<=b, ensures k*a<=k*b,
{assert(k*a<=k*b) by(nonlinear_arith) requires a<=b;}

proof fn distribute(a:nat,b:nat,c:nat)
    ensures a*(b+c)==a*b+a*c, (a+b)*c==a*c+b*c,
{assert(a*(b+c)==a*b+a*c && (a+b)*c==a*c+b*c) by(nonlinear_arith);}
proof fn associate(a:nat,b:nat,c:nat)
    ensures a*(b*c)==(a*b)*c, a*(b*c)==b*(a*c),
{assert(a*(b*c)==(a*b)*c && a*(b*c)==b*(a*c)) by(nonlinear_arith);}

proof fn forest_tangent(a:Forest,m:nat,cap:nat,scale:nat,target:nat)
    requires spread(a,cap),
    ensures 2*scale*target*credited(a,m) <= outer(a)*(target*target)+scale*scale*m*(cap*credited(a,m)+alarms(a,m)),
    decreases a.len(),
{
    if a.len()>0 {
        let old=a.drop_last();let b=a.last();let w=b.prefix_weight;
        assert(forall|i:int| 0<=i<old.len() ==> #[trigger] old[i]==a[i]);
        forest_tangent(old,m,cap,scale,target);
        let p=covered(b.continuations,m);let f=comparisons(b.continuations,m);
        let k=credited(old,m);let g=alarms(old,m);let u=outer(old);
        assert(credited(a,m)==k+w*p && outer(a)==u+w && alarms(a,m)==g+w*f);
        let lo=2*scale*target*p;
        let hi=scale*scale*(m*(cap*p+f))+target*target;
        if w>0 {
            assert(concentrated(b.continuations,cap));
            fork_bound(b.continuations,m,cap);tangent(scale,target,p);
            times(scale*scale,p*p,m*(cap*p+f));
            assert(lo<=hi);
            times(w,lo,hi);
        } else {assert(w==0);assert(w*lo==0 && w*hi==0) by(nonlinear_arith) requires w==0;}
        assert(w*lo<=w*hi);
        let alpha=2*scale*target;let beta=scale*scale*m;let theta=target*target;
        let old_terms=cap*k+g;
        let terms=cap*p+f;
        distribute(alpha,k,w*p);associate(alpha,w,p);
        distribute(cap,k,w*p);associate(cap,w,p);
        distribute(w,cap*p,f);
        assert(cap*(k+w*p)+(g+w*f)==old_terms+w*terms);
        distribute(beta,old_terms,w*terms);associate(beta,w,terms);
        distribute(u,w,theta);
        associate(scale*scale,m,terms);
        assert(hi==beta*terms+theta);
        distribute(w,beta*terms,theta);
        assert((u+w)*theta+beta*(cap*(k+w*p)+(g+w*f))==
               u*theta+beta*old_terms+w*hi);
        assert(alpha*(k+w*p)==alpha*k+w*lo);
        assert(alpha*k<=u*theta+beta*old_terms);
    } else {assert(outer(a)==0 && credited(a,m)==0 && alarms(a,m)==0);}
}

pub proof fn add_ticket(r:Rows,t:Ticket,m:nat)
    ensures covered(r.push(t),m)==covered(r,m)+
        if t.slot.is_some() && t.slot.unwrap()<m {t.weight} else {0nat},
    decreases m,
{
    if m>0 {
        let i=(m-1) as nat;
        add_ticket(r,t,i);
        assert(r.push(t).drop_last() =~= r);
        assert(count(r.push(t),i)==count(r,i)+if t.slot==Some(i){t.weight}else{0nat});
    }
}

pub proof fn joint(a:Forest,m:nat,cap:nat)
    requires spread(a,cap),
    ensures credited(a,m)*credited(a,m)<=outer(a)*m*(cap*credited(a,m)+alarms(a,m)),
{
    let w=outer(a);let k=credited(a,m);let f=alarms(a,m);
    // Scale one also covers a forest of zero total prefix weight.
    if w==0 {
        zero(a,m);
    } else {
        forest_tangent(a,m,cap,w,k);
        assert(k*k<=w*m*(cap*k+f)) by(nonlinear_arith)
            requires w>0, 2*w*k*k<=w*(k*k)+w*w*m*(cap*k+f);
    }
}

proof fn zero(a:Forest,m:nat)
    requires outer(a)==0, ensures credited(a,m)==0, decreases a.len(),
{
    if a.len()>0 {
        let old=a.drop_last();assert(a.last().prefix_weight==0 && outer(old)==0);zero(old,m);
        assert(credited(a,m)==credited(old,m)+a.last().prefix_weight*covered(a.last().continuations,m));
    }
}
}
