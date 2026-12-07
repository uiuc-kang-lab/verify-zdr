use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::power::*;

verus! {
pub open spec fn prime()->int { 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319int }
pub open spec fn b()->int { 27580193559959705877849011840389048093056905856361568521428707301988689241309860865136260764883745107765439761230575int }
pub open spec fn rhs(x:int)->int { (x*x*x-3*x+b())%prime() }
pub open spec fn native_rhs(x:int)->int {
    let p=prime();
    let x2=(x*x)%p;
    let x3=(x2*x)%p;
    let twice=(x+x)%p;
    let triple=(twice+x)%p;
    ((x3-triple)%p+b())%p
}

pub proof fn polynomial(x:int)
    requires 0<=x<prime()
    ensures native_rhs(x)==rhs(x),0<=rhs(x)<prime()
{
    let p=prime();
    lemma_mul_mod_noop_left(x*x,x,p);
    lemma_add_mod_noop(x+x,x,p);
    lemma_sub_mod_noop(x*x*x,3*x,p);
    lemma_add_mod_noop(x*x*x-3*x,b(),p);
}

pub open spec fn exp()->nat { ((prime()+1)/4) as nat }
pub open spec fn candidate(a:int)->int { pow(a,exp())%prime() }
pub open spec fn admitted(a:int,c:int,bit:int)->bool {
    (c*c)%prime()==a && (c!=0 || bit==0)
}
pub open spec fn native_root(a:int,c:int)->Option<int> {
    if a==0 || a==1 {Some(a)} else if (c*c)%prime()==a {Some(c)} else {None}
}
pub open spec fn select(c:int,bit:int)->int {if c%2==bit {c} else {prime()-c}}
pub open spec fn passed(x:int,power:int,bit:int)->Option<(int,int)> {
    match native_root(native_rhs(x),power) {
        None=>None,
        Some(c)=>if c==0 && bit==1 {None} else {Some((x,select(c,bit)))}
    }
}

pub proof fn opposite(c:int,bit:int)
    requires 0<=c<prime(),0<=bit<=1,c!=0 || bit==0
    ensures 0<=select(c,bit)<prime(),select(c,bit)%2==bit,
            (select(c,bit)*select(c,bit))%prime()==(c*c)%prime()
{
    if c%2!=bit {
        let p=prime();
        assert((p-c)*(p-c)==c*c+(p-2*c)*p) by(nonlinear_arith);
        lemma_mod_multiples_vanish(p-2*c,c*c,p);
    }
}

/// Independent of how the nontrivial candidate was generated, the native
/// output satisfies the requested curve equation and public parity.
pub proof fn sound(x:int,power:int,bit:int)
    requires 0<=x<prime(),0<=power<prime(),0<=bit<=1
    ensures forall|y:int| passed(x,power,bit)==Some((x,y)) ==>
            0<=y<prime() && y%2==bit && (y*y)%prime()==rhs(x)
{
    polynomial(x);
    if let Some(c)=native_root(native_rhs(x),power) {
        if c!=0 || bit==0 {opposite(c,bit);}
    }
}

pub proof fn zero_cases()
    ensures admitted(0,0,0),!admitted(0,0,1)
{}

pub proof fn selected(x:int,bit:int)
    requires 0<=x<prime(),0<=bit<=1
    ensures ({
        let a=rhs(x); let c=candidate(a);
        passed(x,c,bit)==if admitted(a,c,bit) {Some((x,select(c,bit)))} else {None}
    })
{
    polynomial(x);
    let a=rhs(x);
    let c=candidate(a);
    if a==0 {
        lemma0_pow(exp());assert(c==0);assert((c*c)%prime()==0);
    } else if a==1 {
        lemma1_pow(exp());assert(c==1);assert((c*c)%prime()==1);
    }
    if (c*c)%prime()==a {
        assert(native_root(a,c)==Some(c));
        if c==0 {assert(bit==0 || bit==1);}
    } else {assert(native_root(a,c)==None);}
}
}
