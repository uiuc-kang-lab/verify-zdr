use vstd::prelude::*;
verus! {

pub open spec fn prime()->int {
    39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319int
}

pub open spec fn radix(n:nat)->int decreases n {
    if n==0 {1} else { 18446744073709551616int*radix((n-1) as nat) }
}

proof fn positive(n:nat) ensures radix(n)>=1 decreases n {
    if n>0 { positive((n-1) as nat); }
}

pub open spec fn packed(a:Seq<int>)->int decreases a.len() {
    if a.len()==0 {0}
    else { packed(a.drop_last())+radix((a.len()-1) as nat)*a.last() }
}

pub proof fn overlap_words(a:Seq<int>,b:Seq<int>,out:Seq<int>,carry:Seq<int>)
    requires a.len()==b.len()==out.len(),carry.len()==a.len()+1,
        forall|j:int| 0<=j<a.len()==> a[j]-b[j]-carry[j]==#[trigger] out[j]-18446744073709551616int*carry[j+1]
    ensures packed(a)-packed(b)-carry[0]==packed(out)-radix(a.len())*carry[a.len() as int]
    decreases a.len()
{
    if a.len()>0 {
        let j=(a.len()-1) as int;
        assert forall|i:int| 0<=i<a.drop_last().len() implies
            a.drop_last()[i]-b.drop_last()[i]-carry.drop_last()[i]==#[trigger] out.drop_last()[i]-18446744073709551616int*carry.drop_last()[i+1] by {
                assert(out.drop_last()[i]==out[i]);
        }
        overlap_words(a.drop_last(),b.drop_last(),out.drop_last(),carry.drop_last());
        let r=radix(j as nat);
        assert(packed(a)-packed(b)-carry[0]==packed(out)-radix(a.len())*carry[a.len() as int]) by(nonlinear_arith)
          requires packed(a)==packed(a.drop_last())+r*a[j],packed(b)==packed(b.drop_last())+r*b[j],
            packed(out)==packed(out.drop_last())+r*out[j],radix(a.len())==r*18446744073709551616int,
            a[j]-b[j]-carry[j]==out[j]-18446744073709551616int*carry[j+1],
            packed(a.drop_last())-packed(b.drop_last())-carry[0]==packed(out.drop_last())-r*carry[j],
            j+1==a.len();
    }
}

pub struct Parts {
    pub overlap:nat, pub extra:nat, pub a_low:int, pub a_high:int,
    pub low:int, pub high:int, pub low_borrow:int, pub final_borrow:int,
}

impl Parts {
    // These are the postconditions of the original overlap subtraction and
    // the native high-tail propagation on the remaining words.
    pub open spec fn native(self,a:int,b:int)->bool {
        let k=radix(self.overlap);
        let m=radix(self.extra);
        &&& self.overlap+self.extra<=6
        &&& 0<=self.a_low<k && 0<=self.a_high<m
        &&& a==self.a_low+k*self.a_high && 0<=b<k
        &&& 0<=self.low<k && 0<=self.high<m
        &&& 0<=self.low_borrow<=1 && 0<=self.final_borrow<=1
        &&& self.a_low-b==self.low-k*self.low_borrow
        &&& self.a_high-self.low_borrow==self.high-m*self.final_borrow
    }

    pub open spec fn magnitude(self)->int {self.low+radix(self.overlap)*self.high}
}

pub proof fn section(n:nat,x:int,y:int)
    requires 0<=x<radix(n),0<=y<=radix(n)
    ensures x-y==(x-y)%radix(n)-radix(n)*(if x<y {1int} else {0int})
{
    let k=radix(n);
    positive(n);
    if x<y {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(x-y,k);
        vstd::arithmetic::div_mod::lemma_small_mod((x-y+k) as nat,k as nat);
    } else {
        vstd::arithmetic::div_mod::lemma_small_mod((x-y) as nat,k as nat);
    }
}

pub proof fn unsigned(a:int,b:int,z:Parts)
    requires 0<=b<=a,z.native(a,b)
    ensures z.final_borrow==0,z.magnitude()==a-b
{
    let k=radix(z.overlap);
    let m=radix(z.extra);
    positive(z.overlap);positive(z.extra);
    assert(a-b==z.low+k*(z.high-m*z.final_borrow)) by(nonlinear_arith)
        requires a==z.a_low+k*z.a_high,z.a_low-b==z.low-k*z.low_borrow,
                 z.a_high-z.low_borrow==z.high-m*z.final_borrow;
    if z.final_borrow==1 {
        assert(z.high-m<= -1);
        vstd::arithmetic::mul::lemma_mul_inequality(z.high-m,-1,k);
        assert(k*(z.high-m)==(z.high-m)*k) by(nonlinear_arith);
        assert(false);
    }
}

pub open spec fn signed_result(a:int,b:int,first:Parts)->int {
    if a==b {0} else if a>b {first.magnitude()} else {-first.magnitude()}
}

pub open spec fn returned(a:int,b:int,first:Parts,correction:Parts)->int {
    if signed_result(a,b,first)<0 { correction.magnitude() } else {signed_result(a,b,first)}
}

pub proof fn field_sub(a:int,b:int,first:Parts,correction:Parts)
    requires 0<=a<prime(),0<=b<prime(),
             a>b ==> first.native(a,b),a<b ==> first.native(b,a),
             a<b ==> correction.native(prime(),first.magnitude())
    ensures signed_result(a,b,first)==a-b,
            0<=returned(a,b,first,correction)<prime(),
            returned(a,b,first,correction)==(a-b)%prime(),
            a<b ==> (0<first.magnitude()<prime() && correction.final_borrow==0)
{
    if a>b {unsigned(a,b,first);}
    if a<b {
        unsigned(b,a,first);unsigned(prime(),first.magnitude(),correction);
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(a-b,prime());
    }
}

pub proof fn invert_y(y:int,sub:Parts)
    requires 0<y<prime(),sub.native(prime(),y)
    ensures sub.magnitude()==(-y)%prime(),0<sub.magnitude()<prime()
{
    unsigned(prime(),y,sub);
    vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(-y,prime());
}
}
