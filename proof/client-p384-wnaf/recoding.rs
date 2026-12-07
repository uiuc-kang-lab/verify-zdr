use vstd::prelude::*;
verus! {

pub open spec fn power(k:nat)->int decreases k {
    if k==0 { 1 } else { 2*power((k-1) as nat) }
}

proof fn positive(k:nat) ensures power(k)>=1 decreases k {
    if k>0 { positive((k-1) as nat); }
}

proof fn monotone(a:nat,b:nat) requires a<=b ensures power(a)<=power(b) decreases b {
    if a<b { monotone(a,(b-1) as nat); positive((b-1) as nat); }
}

pub open spec fn digit(v:int,b:int,near:bool)->int {
    if v%2==0 { 0 }
    else if v<b { v }
    else if near { v-b }
    else { v-2*b }
}

pub open spec fn next(v:int,tail:int,b:int,near:bool)->int {
    (v-digit(v,b,near))/2+b*(tail%2)
}

pub open spec fn digits(v:int,tail:int,w:nat,t:nat)->Seq<int> decreases t {
    let near=t<=w+2;
    let b=power(w);
    if t==0 || (v==0 && near) { Seq::empty() }
    else { seq![digit(v,b,near)] + digits(next(v,tail,b,near),tail/2,w,(t-1) as nat) }
}

pub open spec fn value(a:Seq<int>)->int decreases a.len() {
    if a.len()==0 { 0 } else { a[0]+2*value(a.drop_first()) }
}

pub open spec fn legal(d:int,b:int)->bool {
    d==0 || (d%2==1 && -b<d<b && 0<=(if d<0 {-d} else {d})/2<b/2)
}

pub open spec fn live(v:int,tail:int,w:nat,t:nat)->bool {
    &&& 1<=w<=4
    &&& 0<=v<=2*power(w)
    &&& tail>=0
    &&& if t<=w+2 { tail==0 && v<power(t) } else { tail<power((t-w-2) as nat) }
}

proof fn window_step(v:int,tail:int,w:nat,t:nat)
    requires live(v,tail,w,t), t>0,
    ensures
        legal(digit(v,power(w),t<=w+2),power(w)),
        v+2*power(w)*tail==digit(v,power(w),t<=w+2)+2*(next(v,tail,power(w),t<=w+2)+2*power(w)*(tail/2)),
        live(next(v,tail,power(w),t<=w+2),tail/2,w,(t-1) as nat)
{
    let b=power(w);
    let near=t<=w+2;
    let d=digit(v,b,near);
    let y=next(v,tail,b,near);
    reveal_with_fuel(power,6);
    assert(b==2 || b==4 || b==8 || b==16);
    assert((v-d)%2==0);
    assert(0<=v-d<=2*b);
    assert(legal(d,b));
    let q=(v-d)/2;
    let hi=tail/2;
    let bit=tail%2;
    assert(v==d+2*q);
    assert(tail==2*hi+bit);
    assert(v+2*b*tail==d+2*(y+2*b*hi)) by(nonlinear_arith)
        requires v==d+2*q,tail==2*hi+bit,y==q+b*bit;
    if near {
        assert(d>=0);
        assert(power(t)==2*power((t-1) as nat));
        assert(y<power((t-1) as nat));
    } else if t==w+3 {
        assert(power((t-1) as nat)==4*b);
    } else {
        assert(power((t-w-2) as nat)==2*power((t-w-3) as nat));
    }
}

pub proof fn suffix(v:int,tail:int,w:nat,t:nat)
    requires live(v,tail,w,t)
    ensures
        digits(v,tail,w,t).len()<=t,
        value(digits(v,tail,w,t))==v+2*power(w)*tail,
        forall|i:int| 0<=i<digits(v,tail,w,t).len()==>legal(#[trigger] digits(v,tail,w,t)[i],power(w)),
        t==0 ==> (v==0 && tail==0),
    decreases t
{
    let b=power(w);
    let near=t<=w+2;
    if t==0 || (v==0 && near) {
        assert(v==0 && tail==0);
    } else {
        window_step(v,tail,w,t);
        let d=digit(v,b,near);
        let y=next(v,tail,b,near);
        suffix(y,tail/2,w,(t-1) as nat);
        let rest=digits(y,tail/2,w,(t-1) as nat);
        let a=digits(v,tail,w,t);
        assert(a==seq![d]+rest);
        assert(a.drop_first() =~= rest);
        assert forall|i:int| 0<=i<a.len() implies legal(#[trigger] a[i],b) by {
            if i>0 { assert(a[i]==rest[i-1]); }
        }
    }
}

// Binary-product law, used to relate the bit fetched by the actual BIGNUM
// helper at ordinal i+w+1 to the low bit of this step's remaining tail.
pub proof fn powers(a:nat,b:nat) ensures power(a+b)==power(a)*power(b) decreases b {
    if b>0 { powers(a,(b-1) as nat); assert(power(a+b)==2*power((a+b-1) as nat));
        assert(power(a+b)==power(a)*power(b)) by(nonlinear_arith)
          requires power(a+b)==2*power((a+b-1) as nat),power((a+b-1) as nat)==power(a)*power((b-1) as nat),power(b)==2*power((b-1) as nat); }
}

pub proof fn tail_next(s:int,w:nat,i:nat)
    requires s>=0, 1<=w<=4
    ensures (s/power(i+w+1))/2==s/power(i+1+w+1)
{
    let k=power(i+w+1);
    positive(i+w+1);
    assert(power(i+1+w+1)==2*k);
    vstd::arithmetic::div_mod::lemma_div_denominator(s,k,2);
}

pub open spec fn recode(s:int,n:nat,w:nat)->Seq<int> {
    if s==0 { seq![0] } else { digits(s%(2*power(w)),s/(2*power(w)),w,n+1) }
}

pub proof fn scalar(s:int,n:nat,w:nat)
    requires 1<=w<=4, n<=384, 0<=s<power(n)
    ensures
        1<=recode(s,n,w).len()<=n+1,
        s!=0 ==> live(s%(2*power(w)),s/(2*power(w)),w,n+1),
        s==0 ==> recode(s,n,w)==seq![0int],
        value(recode(s,n,w))==s,
        forall|i:int| 0<=i<recode(s,n,w).len()==>legal(#[trigger] recode(s,n,w)[i],power(w)),
{
    let b=power(w);
    positive(w);
    positive(n);
    if s==0 {
        assert(recode(s,n,w).drop_first() =~= Seq::empty());
        reveal_with_fuel(value,2);
        assert(value(recode(s,n,w))==0);
    } else {
        let v=s%(2*b);
        let tail=s/(2*b);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(s,2*b);
        if n+1<=w+2 {
            monotone(n,w+1);
            assert(power(w+1)==2*b);
        } else {
            powers((n-w-1) as nat,w+1);
            assert(power(n)==power((n-w-1) as nat)*(2*b));
            let bound=power((n-w-1) as nat);
            assert(v>=0);
            assert(tail<bound) by {
                if tail>=bound {
                    vstd::arithmetic::mul::lemma_mul_inequality(bound,tail,2*b);
                    assert(2*b*tail==tail*(2*b)) by(nonlinear_arith);
                }
            }
        }
        assert(0<=v<2*b);
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(s,2*b);
        if n+1<=w+2 {
            monotone(n,w+1);
            assert(s<2*b);
            assert(tail==0) by {
                if tail>=1 {
                    vstd::arithmetic::mul::lemma_mul_inequality(1,tail,2*b);
                    assert(2*b*tail==tail*(2*b)) by(nonlinear_arith);
                }
            }
        }
        assert(live(v,tail,w,n+1));
        suffix(v,tail,w,n+1);
        assert(value(recode(s,n,w))==v+2*b*tail);
        assert(s==v+2*b*tail) by(nonlinear_arith) requires s==(2*b)*tail+v;
        assert(recode(s,n,w).len()>0) by {
            if recode(s,n,w).len()==0 { assert(value(recode(s,n,w))==0); }
        }
    }
}

// Little-endian BIGNUM limbs expose exactly the original scalar bit.
pub proof fn scalar_bit(s:int,j:nat,k:nat)
    requires s>=0, k<64
    ensures (((s/power(64*j))%power(64))/power(k))%2==(s/power(64*j+k))%2
{
    let u=s/power(64*j);
    let a=power(k);
    let z=power((64-k) as nat);
    positive(64*j); positive(k); positive((64-k) as nat);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(s,power(64*j));
    powers(64*j,k); powers(k,(64-k) as nat);
    vstd::arithmetic::div_mod::lemma_div_denominator(s,power(64*j),a);
    vstd::arithmetic::div_mod::lemma_mod_breakdown(u,a,z);
    vstd::arithmetic::div_mod::lemma_mod_bound(u,a);
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish_fancy((u/a)%z,u%a,a);
    assert(z==2*power((63-k) as nat));
    positive((63-k) as nat);
    vstd::arithmetic::div_mod::lemma_mod_mod(u/a,2,power((63-k) as nat));
}

pub proof fn past_top(s:int,top:nat,j:nat,k:nat)
    requires 0<=s<power(64*top), top<=j
    ensures s/power(64*j+k)==0
{
    monotone(64*top,64*j+k); positive(64*j+k);
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish_fancy(0,s,power(64*j+k));
}

pub proof fn first_window(s:int,w:nat)
    requires s>=0,1<=w<=4
    ensures ((s%power(64))%power(32))%(2*power(w))==s%(2*power(w))
{
    powers(32,32); positive(32);
    vstd::arithmetic::div_mod::lemma_mod_mod(s,power(32),power(32));
    powers(w+1,(31-w) as nat); positive((31-w) as nat); positive(w+1);
    vstd::arithmetic::div_mod::lemma_mod_mod(s,power(w+1),power((31-w) as nat));
}

// These small steps are the local byte store, original next-bit query and
// final count store checked against the ELF. Here i counts the bytes written.
pub open spec fn follows(s:int,n:nat,w:nat,i:nat,v:int,bytes:Seq<int>,reported:nat)->bool
    decreases bytes.len()
{
    let near=i+w+1>=n;
    if v==0 && near { bytes.len()==0 && reported==i }
    else if bytes.len()==0 { false }
    else {
        let tail=s/power(i+w+1);
        &&& bytes[0]==digit(v,power(w),near)
        &&& follows(s,n,w,i+1,next(v,tail,power(w),near),bytes.drop_first(),reported)
    }
}

pub proof fn machine_suffix(s:int,n:nat,w:nat,i:nat,v:int,bytes:Seq<int>,reported:nat)
    requires s>=0,i<=n+1, live(v,s/power(i+w+1),w,(n+1-i) as nat),
             follows(s,n,w,i,v,bytes,reported)
    ensures bytes==digits(v,s/power(i+w+1),w,(n+1-i) as nat), reported==i+bytes.len()
    decreases (n+1-i) as nat
{
    let t=(n+1-i) as nat;
    let tail=s/power(i+w+1);
    let near=t<=w+2;
    if v==0 && near { assert(bytes =~= Seq::empty()); }
    else {
        assert(t>0);
        window_step(v,tail,w,t);
        tail_next(s,w,i);
        machine_suffix(s,n,w,i+1,next(v,tail,power(w),near),bytes.drop_first(),reported);
        assert(bytes =~= seq![bytes[0]]+bytes.drop_first());
    }
}

pub proof fn native_return(s:int,n:nat,w:nat,bytes:Seq<int>,reported:nat)
    requires 1<=w<=4,n<=384,0<=s<power(n),
             if s==0 { bytes==seq![0int] && reported==1 }
             else { follows(s,n,w,0,s%(2*power(w)),bytes,reported) }
    ensures 1<=reported<=n+1,reported<=385,reported==bytes.len(),bytes==recode(s,n,w),value(bytes)==s,
            forall|i:int| 0<=i<bytes.len()==>legal(#[trigger] bytes[i],power(w))
{
    scalar(s,n,w);
    if s!=0 {
        assert(power(w+1)==2*power(w));
        machine_suffix(s,n,w,0,s%(2*power(w)),bytes,reported);
    }
}
}
