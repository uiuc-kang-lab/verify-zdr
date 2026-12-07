pub mod packet_math {
use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use confined_boundary::receipt_channel_hybrid::guess;

verus! {

// A finite sum of nonnegative resource monomials, each times one primitive
// advantage or the reciprocal-cardinality leaf. Repeated terms add normally.
pub struct Term {
    pub coefficient:nat,
    pub powers:Seq<(nat,nat)>,
    pub leaf:nat,
}
pub struct Assignment {
    pub counts:Seq<nat>,
    pub nums:Seq<nat>,
    pub den:nat,
}
pub open spec fn power(a:nat,k:nat)->nat decreases k {
    if k==0 {1} else {a*power(a,(k-1) as nat)}
}
pub open spec fn product(powers:Seq<(nat,nat)>,counts:Seq<nat>)->nat decreases powers.len() {
    if powers.len()==0 {1} else {
        let (j,k)=powers.last();product(powers.drop_last(),counts)*power(counts[j as int],k)
    }
}
pub open spec fn value(t:Term,counts:Seq<nat>,nums:Seq<nat>)->nat {
    t.coefficient*product(t.powers,counts)*nums[t.leaf as int]
}
pub open spec fn eval(terms:Seq<Term>,counts:Seq<nat>,nums:Seq<nat>)->nat decreases terms.len() {
    if terms.len()==0 {0} else {eval(terms.drop_last(),counts,nums)+value(terms.last(),counts,nums)}
}
pub open spec fn factors_valid(p:Seq<(nat,nat)>,ncounts:nat)->bool {
    forall|i:int| 0<=i<p.len() ==> (#[trigger] p[i]).0<ncounts
}
pub open spec fn wf(terms:Seq<Term>,ncounts:nat,nleaves:nat)->bool {
    forall|i:int| 0<=i<terms.len() ==> ({
        let t=#[trigger] terms[i];t.leaf<nleaves && factors_valid(t.powers,ncounts)
    })
}
pub proof fn appended(terms:Seq<Term>,t:Term,counts:Seq<nat>,nums:Seq<nat>)
    ensures eval(terms.push(t),counts,nums)==eval(terms,counts,nums)+value(t,counts,nums),
{
    assert(terms.push(t).drop_last() =~= terms);
}
pub proof fn wf_append(terms:Seq<Term>,t:Term,ncounts:nat,nleaves:nat)
    requires wf(terms,ncounts,nleaves),t.leaf<nleaves,factors_valid(t.powers,ncounts),
    ensures wf(terms.push(t),ncounts,nleaves),
{
    let all=terms.push(t);
    assert forall|i:int| 0<=i<all.len() implies ({
        let u=#[trigger] all[i];u.leaf<nleaves && factors_valid(u.powers,ncounts)
    }) by {if i<terms.len(){assert(all[i]==terms[i]);}}
}
pub proof fn factor_push(p:Seq<(nat,nat)>,j:nat,k:nat,counts:Seq<nat>)
    ensures product(p.push((j,k)),counts)==product(p,counts)*power(counts[j as int],k),
        factors_valid(p,counts.len()) && j<counts.len() ==> factors_valid(p.push((j,k)),counts.len()),
{
    let all=p.push((j,k));assert(all.drop_last() =~= p);
    if factors_valid(p,counts.len()) && j<counts.len() {
        assert forall|i:int| 0<=i<all.len() implies (#[trigger] all[i]).0<counts.len() by {
            if i<p.len(){assert(all[i]==p[i]);}
        }
    }
}
impl Assignment {
    pub open spec fn numerator(self,terms:Seq<Term>)->nat {eval(terms,self.counts,self.nums)}
    pub open spec fn covered_by(self,cap:Assignment)->bool {
        &&& self.den>0 && cap.den>0 && self.counts.len()==cap.counts.len() && self.nums.len()==cap.nums.len()
        &&& forall|i:int| 0<=i<self.counts.len() ==> #[trigger] self.counts[i]<=cap.counts[i]
        &&& forall|i:int| 0<=i<self.nums.len() ==> (#[trigger] self.nums[i])*cap.den<=cap.nums[i]*self.den
    }
}

proof fn multiply_le(a:nat,b:nat,x:nat,y:nat)
    requires a<=b,x<=y,
    ensures a*x<=b*y,
{assert(a*x<=b*y) by(nonlinear_arith) requires a<=b,x<=y,0<=a,0<=x;}

pub proof fn powers_increase(a:nat,b:nat,k:nat)
    requires a<=b,
    ensures power(a,k)<=power(b,k),
    decreases k,
{
    if k>0 {
        let n=(k-1) as nat;
        powers_increase(a,b,n);
        multiply_le(a,b,power(a,n),power(b,n));
    }
}

pub proof fn product_increases(p:Seq<(nat,nat)>,a:Assignment,b:Assignment)
    requires a.covered_by(b),factors_valid(p,a.counts.len()),
    ensures product(p,a.counts)<=product(p,b.counts),
    decreases p.len(),
{
    if p.len()>0 {
        let q=p.drop_last();let (j,k)=p.last();
        assert(p[p.len()-1]==(j,k));
        assert forall|i:int|0<=i<q.len() implies (#[trigger] q[i]).0<a.counts.len() by {assert(q[i]==p[i]);}
        product_increases(q,a,b);powers_increase(a.counts[j as int],b.counts[j as int],k);
        multiply_le(product(q,a.counts),product(q,b.counts),power(a.counts[j as int],k),power(b.counts[j as int],k));
    }
}

pub proof fn polynomial_bound(terms:Seq<Term>,a:Assignment,b:Assignment)
    requires a.covered_by(b),wf(terms,a.counts.len(),a.nums.len()),
    ensures a.numerator(terms)*b.den<=b.numerator(terms)*a.den,
    decreases terms.len(),
{
    if terms.len()>0 {
        let q=terms.drop_last();let t=terms.last();
        assert(terms[terms.len()-1]==t);
        assert forall|i:int| 0<=i<q.len() implies ({
            let u=#[trigger] q[i];u.leaf<a.nums.len() && factors_valid(u.powers,a.counts.len())
        }) by {assert(q[i]==terms[i]);}
        polynomial_bound(q,a,b);
        product_increases(t.powers,a,b);
        let c=t.coefficient;let ap=product(t.powers,a.counts);let bp=product(t.powers,b.counts);
        let x=a.nums[t.leaf as int];let y=b.nums[t.leaf as int];
        assert(x*b.den<=y*a.den);
        multiply_le(c,c,ap,bp);multiply_le(c*ap,c*bp,x*b.den,y*a.den);
        let av=value(t,a.counts,a.nums);let bv=value(t,b.counts,b.nums);
        assert(av*b.den<=bv*a.den) by(nonlinear_arith)
            requires av==c*ap*x,bv==c*bp*y,(c*ap)*(x*b.den)<=(c*bp)*(y*a.den);
        let n=a.numerator(q);let m=b.numerator(q);
        assert(a.numerator(terms)==n+av);assert(b.numerator(terms)==m+bv);
        assert((n+av)*b.den<=(m+bv)*a.den) by(nonlinear_arith)
            requires n*b.den<=m*a.den,av*b.den<=bv*a.den;
    } else {assert(a.numerator(terms)==0 && b.numerator(terms)==0);}
}

// An arbitrary list of positive-denominator risk bounds has an exact common
// denominator. Including (1,H) treats 1/|hashoutput_t| as a real summand.
pub struct Fraction {pub num:nat,pub den:nat}
pub open spec fn positive(r:Seq<Fraction>)->bool {
    forall|i:int|0<=i<r.len() ==> (#[trigger] r[i]).den>0
}
pub open spec fn denominator(r:Seq<Fraction>)->nat decreases r.len() {
    if r.len()==0 {1} else {denominator(r.drop_last())*r.last().den}
}
pub open spec fn excluding(r:Seq<Fraction>,i:int)->nat decreases r.len() {
    if r.len()==0 {1}
    else if i==r.len()-1 {denominator(r.drop_last())}
    else {excluding(r.drop_last(),i)*r.last().den}
}
pub open spec fn normalized(r:Seq<Fraction>)->Seq<nat> {
    Seq::new(r.len(),|i:int|r[i].num*excluding(r,i))
}
pub proof fn common_denominator(r:Seq<Fraction>)
    requires positive(r),
    ensures denominator(r)>0,
        forall|i:int|0<=i<r.len() ==> (#[trigger] excluding(r,i))*r[i].den==denominator(r),
        forall|i:int|0<=i<r.len() ==> (#[trigger] normalized(r)[i])*r[i].den==r[i].num*denominator(r),
    decreases r.len(),
{
    if r.len()>0 {
        let q=r.drop_last();let t=r.last();assert(r[r.len()-1]==t);
        assert forall|i:int|0<=i<q.len() implies (#[trigger] q[i]).den>0 by {assert(q[i]==r[i]);}
        common_denominator(q);
        assert(denominator(r)>0) by(nonlinear_arith) requires denominator(r)==denominator(q)*t.den,denominator(q)>0,t.den>0;
        assert forall|i:int|0<=i<r.len() implies (#[trigger] excluding(r,i))*r[i].den==denominator(r) by {
            if i<q.len() {
                assert(q[i]==r[i]);assert(excluding(q,i)*q[i].den==denominator(q));
                assert((excluding(q,i)*t.den)*r[i].den==denominator(q)*t.den) by(nonlinear_arith)
                    requires excluding(q,i)*r[i].den==denominator(q);
            }
        }
        assert forall|i:int|0<=i<r.len() implies (#[trigger] normalized(r)[i])*r[i].den==r[i].num*denominator(r) by {
            assert(excluding(r,i)*r[i].den==denominator(r));
            assert(normalized(r)[i]*r[i].den==r[i].num*denominator(r)) by(nonlinear_arith)
                requires normalized(r)[i]==r[i].num*excluding(r,i),excluding(r,i)*r[i].den==denominator(r);
        }
    }
}
pub proof fn reciprocal(r:Seq<Fraction>,i:int,h:nat)
    requires positive(r),0<=i<r.len(),r[i].num==1,r[i].den==h,
    ensures h>0,normalized(r)[i]*h==denominator(r),denominator(r)>0,
{common_denominator(r);}

// Another exact common scale can be used when all supplied denominators
// divide it. In particular a cardinality H contributes D/H.
pub proof fn scale_fraction(n:nat,h:nat,d:nat)
    requires h>0,d>0,d%h==0,
    ensures (n*(d/h))*h==n*d,
{
    lemma_fundamental_div_mod(d as int,h as int);
    let k=d/h; assert(d==h*k);
    assert((n*k)*h==n*d) by(nonlinear_arith) requires d==h*k;
}

pub open spec fn signed(correct:nat,wrong:nat,w:nat,num:nat,den:nat)->bool {
    w>0 && den>0 && correct*den<=wrong*den+2*w*num
}
pub open spec fn epsilon(w:nat,num:nat,den:nat)->nat {
    let floor=(w*num)/den;if floor<w {floor}else{w}
}
pub proof fn quantized(w:nat,num:nat,den:nat)
    requires den>0,
    ensures epsilon(w,num,den)<=w,epsilon(w,num,den)*den<=w*num,
        epsilon(w,num,den)<w ==> (epsilon(w,num,den)+1)*den>w*num,
{
    let n=w*num;let q=n/den;let r=n%den;
    lemma_fundamental_div_mod(n as int,den as int);assert(n==den*q+r);assert(r<den);
    assert(q*den==den*q) by(nonlinear_arith);
    assert((q+1)*den==den*q+den) by(nonlinear_arith);
    if q>=w {multiply_le(w,q,den,den);}
}
pub proof fn orientation(pass0:nat,pass1:nat,w:nat)
    requires pass0<=w,pass1<=w,
    ensures guess(pass0,pass1,w)+guess(pass1,pass0,w)==2*w,
        (guess(pass0,pass1,w) as int)-(guess(pass1,pass0,w) as int)==2*((pass1 as int)-(pass0 as int)),
{}

proof fn floor_upper(n:nat,d:nat,k:nat)
    requires d>0,k*d<=n,
    ensures k<=n/d,
{
    lemma_fundamental_div_mod(n as int,d as int);
    let q=n/d;let r=n%d;
    assert(n==d*q+r);assert(r<d);
    if k>q {
        multiply_le(d,d,q+1,k);
        assert(d*(q+1)==d*q+d) by(nonlinear_arith);
        assert(d*k==k*d) by(nonlinear_arith);
        assert(n<d*(q+1));
    }
}
pub proof fn signed_bound(pass0:nat,pass1:nat,w:nat,num:nat,den:nat,cap_num:nat,cap_den:nat)
    requires pass0<=w,pass1<=w,cap_den>0,
        signed(guess(pass0,pass1,w),guess(pass1,pass0,w),w,num,den),num*cap_den<=cap_num*den,
    ensures guess(pass0,pass1,w)<=guess(pass1,pass0,w)+2*epsilon(w,cap_num,cap_den),
        epsilon(w,cap_num,cap_den)<=w,
{
    orientation(pass0,pass1,w);
    let g=guess(pass0,pass1,w);let o=guess(pass1,pass0,w);
    if pass1>=pass0 {
        let delta=(pass1-pass0) as nat;
        assert(g==o+2*delta);
        assert(delta*den<=w*num) by(nonlinear_arith) requires g==o+2*delta,g*den<=o*den+2*w*num;
        multiply_le(delta*den,w*num,cap_den,cap_den);
        multiply_le(w,w,num*cap_den,cap_num*den);
        assert(delta*cap_den<=w*cap_num) by(nonlinear_arith)
            requires (delta*den)*cap_den<=(w*num)*cap_den,w*(num*cap_den)<=w*(cap_num*den),den>0;
        floor_upper(w*cap_num,cap_den,delta);
        assert(delta<=w);
        assert(delta<=epsilon(w,cap_num,cap_den));
    }
}

pub proof fn packet_budget(terms:Seq<Term>,forward:Assignment,reverse:Assignment,cap:Assignment,pass0:nat,pass1:nat,w:nat)
    requires w>0,pass0<=w,pass1<=w,wf(terms,cap.counts.len(),cap.nums.len()),
        forward.covered_by(cap),reverse.covered_by(cap),
        signed(guess(pass0,pass1,w),guess(pass1,pass0,w),w,forward.numerator(terms),forward.den),
        signed(guess(pass1,pass0,w),guess(pass0,pass1,w),w,reverse.numerator(terms),reverse.den),
    ensures ({
        let e=epsilon(w,cap.numerator(terms),cap.den);
        &&& e<=w
        &&& guess(pass0,pass1,w)<=guess(pass1,pass0,w)+2*e
        &&& guess(pass1,pass0,w)<=guess(pass0,pass1,w)+2*e
        &&& pass0<=pass1+e && pass1<=pass0+e
    }),
{
    polynomial_bound(terms,forward,cap);polynomial_bound(terms,reverse,cap);
    signed_bound(pass0,pass1,w,forward.numerator(terms),forward.den,cap.numerator(terms),cap.den);
    signed_bound(pass1,pass0,w,reverse.numerator(terms),reverse.den,cap.numerator(terms),cap.den);
    orientation(pass0,pass1,w);
}
}
}
