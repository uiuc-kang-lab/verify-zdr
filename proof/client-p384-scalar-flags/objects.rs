use vstd::prelude::*;
use crate::recoding::{self, power};
verus! {

pub open spec fn length(top:nat,h:nat)->nat {
    if top==0 { 0 } else { (64*(top-1)+h) as nat }
}

// The native mask becomes all ones exactly after visiting the top limb.
// Index i is the number of allocated limbs already visited.
pub open spec fn accumulator(top:nat,h:nat,i:nat)->nat {
    if top==0 { (64*i)%4294967296 }
    else if i<top { 64*i }
    else { length(top,h) }
}

pub open spec fn increment(top:nat,h:nat,i:nat)->nat {
    if top==0 || i+1<top { 64 }
    else if i+1==top { h }
    else { 0 }
}

pub open spec fn scan(top:nat,h:nat,i:nat)->nat decreases i {
    if i==0 { 0 }
    else { (scan(top,h,(i-1) as nat)+increment(top,h,(i-1) as nat))%4294967296 }
}

pub proof fn scan_prefix(top:nat,h:nat,i:nat)
    requires top<=6,h<=64
    ensures scan(top,h,i)==accumulator(top,h,i)
    decreases i
{
    if i>0 {
        let j=(i-1) as nat;
        scan_prefix(top,h,j);
        if top==0 {
            vstd::arithmetic::div_mod::lemma_add_mod_noop((64*j) as int,64,4294967296);
            assert(64*j+64==64*i);
        }
    }
}

pub open spec fn observed(flagged:bool,top:nat,h:nat,capacity:nat)->nat {
    if !flagged { length(top,h) }
    else if top==0 { 0 }
    else { scan(top,h,capacity) }
}

pub proof fn both_paths(top:nat,h:nat,capacity:nat)
    requires top<=6,h<=64,top<=capacity<=2147483647
    ensures observed(false,top,h,capacity)==observed(true,top,h,capacity)==length(top,h),
            length(top,h)<=384
{
    scan_prefix(top,h,capacity);
}

pub open spec fn normalized(s:int,top:nat,h:nat)->bool {
    &&& 0<=s
    &&& top<=6
    &&& if top==0 {s==0 && h==0} else {
        let word=s/power((64*(top-1)) as nat);
        &&& 1<=h<=64
        &&& power((h-1) as nat)<=word<power(h)
    }
}

proof fn positive(k:nat) ensures power(k)>0 decreases k {
    if k>0 { positive((k-1) as nat); }
}

pub proof fn exact_bits(s:int,top:nat,h:nat)
    requires normalized(s,top,h)
    ensures 0<=s<power(length(top,h)),length(top,h)<=384,
            top==0 ==> length(top,h)==0,
            top>0 ==> (s>0 && power((length(top,h)-1) as nat)<=s)
{
    if top>0 {
        let shift=(64*(top-1)) as nat;
        let base=power(shift);
        let hi=s/base;
        let rem=s%base;
        let low=power((h-1) as nat);
        let high=power(h);
        positive(shift); positive((h-1) as nat);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(s,base);
        vstd::arithmetic::div_mod::lemma_mod_bound(s,base);
        recoding::powers(shift,(h-1) as nat);
        recoding::powers(shift,h);
        vstd::arithmetic::mul::lemma_mul_inequality(low,hi,base);
        vstd::arithmetic::mul::lemma_mul_inequality(hi+1,high,base);
        assert(s>=base*low) by(nonlinear_arith)
            requires s==base*hi+rem, rem>=0, low*base<=hi*base;
        assert(s<base*high) by(nonlinear_arith)
            requires s==base*hi+rem, rem<base, (hi+1)*base<=high*base;
        positive((length(top,h)-1) as nat);
    }
}

// The recoder's two ABI cases are unchanged. Its zero branch writes [0] and 1;
// its nonzero branch supplies the original digit/bit/count loop relation.
pub open spec fn supplied(s:int,n:nat,w:nat,bytes:Seq<int>,reported:nat)->bool {
    if s==0 { bytes==seq![0int] && reported==1 }
    else { recoding::follows(s,n,w,0,s%(2*power(w)),bytes,reported) }
}

pub proof fn native_recoder(s:int,top:nat,h:nat,cap:nat,flagged:bool,w:nat,bytes:Seq<int>,reported:nat)
    requires normalized(s,top,h),top<=cap<=2147483647,1<=w<=4,
             supplied(s,observed(flagged,top,h,cap),w,bytes,reported)
    ensures observed(flagged,top,h,cap)==length(top,h),
            1<=reported<=length(top,h)+1,reported<=385,reported==bytes.len(),
            bytes==recoding::recode(s,length(top,h),w),recoding::value(bytes)==s,
            forall|i:int| 0<=i<bytes.len()==>recoding::legal(#[trigger] bytes[i],power(w))
{
    both_paths(top,h,cap);
    exact_bits(s,top,h);
    recoding::native_return(s,length(top,h),w,bytes,reported);
}

pub proof fn flags_agree(s:int,top:nat,h:nat,a:nat,b:nat,w:nat,
                         x:Seq<int>,nx:nat,y:Seq<int>,ny:nat)
    requires normalized(s,top,h),top<=a<=2147483647,top<=b<=2147483647,1<=w<=4,
             supplied(s,observed(false,top,h,a),w,x,nx),
             supplied(s,observed(true,top,h,b),w,y,ny)
    ensures x==y,nx==ny
{
    native_recoder(s,top,h,a,false,w,x,nx);
    native_recoder(s,top,h,b,true,w,y,ny);
}
}
