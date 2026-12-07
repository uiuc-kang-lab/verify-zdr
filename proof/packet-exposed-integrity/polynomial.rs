use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;
use crate::{wire_source as src, wire, primitive};
use crate::blind::Candidate;

verus! {
pub open spec fn width()->nat { src::high_bit() }
pub open spec fn prime()->nat { src::field() }
pub open spec fn chunk(b:Seq<u8>, j:nat)->Seq<u8> {
    b.subrange(16*j as int,16*j as int+16)
}
// The first block has the highest power. Zero extends the smaller degree.
pub open spec fn coefficient(b:Seq<u8>, n:nat, i:nat)->nat {
    if i==0 || i>n {0} else {width()+src::le(chunk(b,(n-i) as nat))}
}
pub open spec fn pow(r:nat,i:nat)->nat decreases i {
    if i==0 {1} else {r*pow(r,(i-1) as nat)}
}
pub open spec fn series(b:Seq<u8>, n:nat,r:nat,d:nat)->nat decreases d {
    if d==0 {0} else {series(b,n,r,(d-1) as nat)+coefficient(b,n,d)*pow(r,d)}
}
proof fn shift(b:Seq<u8>,n:nat,r:nat,d:nat)
    requires n>0,
    ensures series(b,n,r,d+1)==(coefficient(b,n,1)+series(b,(n-1) as nat,r,d))*r,
    decreases d {
    if d==0 {assert(pow(r,1)==r);}
    else {
        let k=(d-1) as nat;
        shift(b,n,r,k);
        assert(coefficient(b,n,d+1)==coefficient(b,(n-1) as nat,d));
        assert(series(b,n,r,d+1)==series(b,n,r,d)+coefficient(b,n,d+1)*pow(r,d+1));
        assert(series(b,(n-1) as nat,r,d)==series(b,(n-1) as nat,r,k)+coefficient(b,(n-1) as nat,d)*pow(r,d));
        assert(pow(r,d+1)==r*pow(r,d));
        assert((coefficient(b,n,1)+series(b,(n-1) as nat,r,k))*r+
            coefficient(b,n,d+1)*(r*pow(r,d))==
            (coefficient(b,n,1)+(series(b,(n-1) as nat,r,k)+coefficient(b,n,d+1)*pow(r,d)))*r)
            by(nonlinear_arith);
    }
}
proof fn zero_series(b:Seq<u8>,r:nat,d:nat)
    ensures series(b,0,r,d)==0, decreases d {
    if d>0 {zero_series(b,r,(d-1) as nat);}
}
pub proof fn source_series(b:Seq<u8>,n:nat,r:nat,d:nat)
    requires n<=d,16*n<=b.len(),
    ensures src::accumulator(r,b,n)==series(b,n,r,d)%prime(), decreases n {
    if n==0 {zero_series(b,r,d);assert(src::accumulator(r,b,0)==0);}
    else {
        let k=(n-1) as nat;
        let j=(d-1) as nat;
        shift(b,n,r,j); source_series(b,k,r,j);
        let c=coefficient(b,n,1);let a=series(b,k,r,j);
        assert(c==src::le(b.subrange(16*(n-1),16*n as int))+src::high_bit());
        lemma_add_mod_noop_right(c as int,a as int,prime() as int);
        lemma_mul_mod_noop_left((a%prime()+c) as int,r as int,prime() as int);
        lemma_mul_mod_noop_left((a+c) as int,r as int,prime() as int);
        assert(src::accumulator(r,b,n)==((src::accumulator(r,b,k)+c)*r)%prime());
        assert(series(b,n,r,d)==(a+c)*r);
        assert((a%prime()+c)%prime()==(a+c)%prime());
        assert(((a%prime()+c)*r)%prime()==(((a%prime()+c)%prime())*r)%prime());
        assert(((a+c)*r)%prime()==(((a+c)%prime())*r)%prime());
    }
}
proof fn layout(c:Candidate)
    ensures ({
        let b=primitive::input(c);let n=b.len() as int;let j=(c.ad.len()+primitive::fill(c.ad.len()).len()) as int;
        src::digits(c.ad.len(),8)==b.subrange(n-16,n-8) && src::digits(c.text.len(),8)==b.skip(n-8) &&
        c.ad==b.take(c.ad.len() as int) && c.text==b.subrange(j,j+c.text.len())
    }) {
    let b=primitive::input(c);let n=b.len() as int;let j=(c.ad.len()+primitive::fill(c.ad.len()).len()) as int;
    src::size_of_digits(c.ad.len(),8);src::size_of_digits(c.text.len(),8);
    assert(src::digits(c.ad.len(),8)=~=b.subrange(n-16,n-8));
    assert(src::digits(c.text.len(),8)=~=b.skip(n-8));
    assert(c.ad=~=b.take(c.ad.len() as int));assert(c.text=~=b.subrange(j,j+c.text.len()));
}
#[verifier::spinoff_prover]
pub proof fn distinct_input(a:Candidate,b:Candidate)
    requires a.ad.len()<18446744073709551616nat,b.ad.len()<18446744073709551616nat,
        a.text.len()<18446744073709551616nat,b.text.len()<18446744073709551616nat,
        a.ad!=b.ad || a.text!=b.text,
    ensures primitive::input(a)!=primitive::input(b) {
    hide(primitive::input);
    layout(a);layout(b);
    assert(crate::blind::size(256,8)==18446744073709551616nat) by(compute_only);
    wire::value(a.ad.len(),8);wire::value(b.ad.len(),8);
    wire::value(a.text.len(),8);wire::value(b.text.len(),8);
}
proof fn coefficient_range(b:Seq<u8>,n:nat,i:nat)
    requires 0<i<=n,16*n<=b.len(),
    ensures width()<=coefficient(b,n,i)<2*width() {
    let s=chunk(b,(n-i) as nat);assert(s.len()==16);
    wire::canonical(s);wire::width();
}
// A differing coefficient at a positive exponent cannot be canceled by a tag lift.
pub proof fn distinct_coefficient(a:Seq<u8>,b:Seq<u8>,n:nat,m:nat)
    requires a!=b,16*n==a.len(),16*m==b.len(),
    ensures exists|i:nat| 0<i && (i<=n || i<=m) &&
        ((#[trigger] coefficient(a,n,i) as int-coefficient(b,m,i) as int)%prime() as int)!=0 {
    let i=if n!=m { if n>m {n} else {m} } else {
        if forall|j:int| 0<=j<a.len() ==> #[trigger] a[j]==b[j] {assert(a=~=b);}
        let j=choose|j:int| 0<=j<a.len() && #[trigger] a[j]!=b[j];
        let h=(j/16) as nat;
        lemma_fundamental_div_mod(j,16);
        let x=chunk(a,h);let y=chunk(b,h);
        assert(x[j%16]!=y[j%16]);
        assert(x.len()==16 && y.len()==16);
        if src::le(x)==src::le(y) { wire::inject(x,y); }
        (n-h) as nat
    };
    if i<=n {coefficient_range(a,n,i);} if i<=m {coefficient_range(b,m,i);}
    let v=coefficient(a,n,i) as int-coefficient(b,m,i) as int;
    assert(v!=0 && -((prime()) as int)<v<prime() as int);
    lemma_fundamental_div_mod(v,prime() as int);
    if v%prime() as int==0 {
        assert(v==0) by(nonlinear_arith) requires
            -(prime() as int)<v<prime() as int,v==prime() as int*(v/prime() as int),prime()>0;
    }
}
// Conditioning on a single exposed tag leaves one and only one pad for every multiplier.
pub open spec fn inverse_pad(u:nat,h:nat)->int { (u as int-h as int)%width() as int }
pub proof fn exposed_pad(u:nat,h:nat,s:nat)
    requires u<width(),s<width(),
    ensures (u==(h+s)%width())==(s as int==inverse_pad(u,h)),
        (h as int+inverse_pad(u,h))%width() as int==u as int {
    lemma_fundamental_div_mod(u as int-h as int,width() as int);
    lemma_fundamental_div_mod((h+s) as int,width() as int);
    lemma_fundamental_div_mod_converse_mod(h as int+inverse_pad(u,h),width() as int,
        -((u as int-h as int)/width() as int),u as int);
    if u==(h+s)%width() {
        lemma_fundamental_div_mod_converse_mod(u as int-h as int,width() as int,
            -(((h+s)/width()) as int),s as int);
    }
}
pub open spec fn lift(t:nat,u:nat,j:int)->int { (t as int-u as int)%width() as int+(j-4)*width() as int }
pub proof fn eight_lifts(h:nat,g:nat,s:nat,t:nat,u:nat)
    requires h<prime(),g<prime(),s<width(),t==(h+s)%width(),u==(g+s)%width(),
    ensures exists|j:int| 0<=j<8 && h as int-g as int==#[trigger] lift(t,u,j) {
    let m=width() as int;let z=(t as int-u as int)%m;
    let k=((h+s)/width()) as int-((g+s)/width()) as int+(t as int-u as int)/m;
    lemma_fundamental_div_mod((h+s) as int,m);
    lemma_fundamental_div_mod((g+s) as int,m);
    lemma_fundamental_div_mod(t as int-u as int,m);
    assert(h as int-g as int==z+k*m);
    assert(-4<=k<=3);
    assert(0<=k+4<8 && h as int-g as int==lift(t,u,k+4));
}

#[verifier::spinoff_prover]
pub proof fn exposed_pair(a:Candidate,b:Candidate,r:nat,s:nat,t:nat,u:nat,d:nat)
    requires a.ad.len()<18446744073709551616nat,b.ad.len()<18446744073709551616nat,
        a.text.len()<18446744073709551616nat,b.text.len()<18446744073709551616nat,
        a.ad!=b.ad || a.text!=b.text,s<width(),
        primitive::input(a).len()/16<=d,primitive::input(b).len()/16<=d,
        t==(src::accumulator(r,primitive::input(a),primitive::input(a).len()/16)+s)%width(),
        u==(src::accumulator(r,primitive::input(b),primitive::input(b).len()/16)+s)%width(),
    ensures ({
        let x=primitive::input(a);let y=primitive::input(b);let n=x.len()/16;let m=y.len()/16;
        (exists|i:nat| 0<i<=d && (#[trigger] coefficient(x,n,i) as int-coefficient(y,m,i) as int)%prime() as int!=0) &&
        (exists|j:int| 0<=j<8 && (series(x,n,r,d) as int-series(y,m,r,d) as int-#[trigger] lift(t,u,j))%prime() as int==0)
    }) {
    hide(primitive::input);hide(coefficient);hide(series);hide(src::accumulator);
    let x=primitive::input(a);let y=primitive::input(b);let n=x.len()/16;let m=y.len()/16;
    primitive::chunks(a);primitive::chunks(b);
    assert(16*n==x.len() && 16*m==y.len()) by(nonlinear_arith) requires x.len()==16*((a.ad.len()+15)/16+(a.text.len()+15)/16+1), y.len()==16*((b.ad.len()+15)/16+(b.text.len()+15)/16+1),n==x.len()/16,m==y.len()/16;
    distinct_input(a,b);distinct_coefficient(x,y,n,m);
    source_series(x,n,r,d);source_series(y,m,r,d);
    let X=series(x,n,r,d) as int;let Y=series(y,m,r,d) as int;let p=prime() as int;
    let h=(X%p) as nat;let g=(Y%p) as nat;
    eight_lifts(h,g,s,t,u);
    let j=choose|j:int| 0<=j<8 && h as int-g as int==#[trigger] lift(t,u,j);
    lemma_fundamental_div_mod(X,p);lemma_fundamental_div_mod(Y,p);
    assert(X-Y-lift(t,u,j)==p*(X/p-Y/p)) by(nonlinear_arith) requires
        X==p*(X/p)+X%p,Y==p*(Y/p)+Y%p,lift(t,u,j)==X%p-Y%p;
    lemma_fundamental_div_mod_converse_mod(X-Y-lift(t,u,j),p,X/p-Y/p,0);
    assert(0<=j<8 && (X-Y-lift(t,u,j))%p==0);
}
pub open spec fn multiplier(raw:u128)->nat {
    (raw & 0x0ffffffc0ffffffc0ffffffc0fffffffu128) as nat
}
pub proof fn source_multiplier(c:Candidate,raw:u128)
    ensures multiplier(raw)<width(), primitive::mac(c,raw as nat)==
        src::accumulator(multiplier(raw),primitive::input(c),primitive::input(c).len()/16) {}
pub proof fn clamp_byte(x:u128,k:u128)
    ensures ((x & k) as u8)==((x as u8) & (k as u8)), (x & k)>>8==((x>>8)&(k>>8)) {
    assert(((x & k) as u8)==((x as u8) & (k as u8)) && (x & k)>>8==((x>>8)&(k>>8))) by(bit_vector);
}
}
