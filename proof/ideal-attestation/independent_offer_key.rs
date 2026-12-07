use confined_boundary::{challenge_sampling as fair, offer, public_key_sampling as fixed};
use vstd::prelude::*;

verus! {

pub type Public = spec_fn(Seq<u8>) -> Seq<u8>;
pub type Policy = spec_fn(Seq<nat>) -> bool;

pub open spec fn agrees(public:Public, target:Seq<u8>, x:nat) -> bool {
    public(fixed::encode(x)) == target
}

pub open spec fn fiber(public:Public, target:Seq<u8>, n:nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else {
        let x = (n-1) as nat;
        fiber(public,target,x) + if agrees(public,target,x) {1nat} else {0nat}
    }
}

// Identify the numeric index used by the native HOL residue theorem on
// precisely the little-endian bytes enumerated by the Verus model.
pub proof fn native_index(i:nat)
    requires i<fixed::alphabet(),
    ensures fixed::alphabet()==fair::power(2,251),
        (fair::rank(fixed::encode(i).reverse())%fair::power(2,254))/8 == i,
{
    fixed::constants(); fixed::decode_index(i); fixed::little_endian(fixed::encode(i));
    let a=fixed::alphabet();let val=fair::rank(fixed::encode(i).reverse());
    assert(fair::power(2,254)==8*fixed::alphabet()) by(compute);
    assert(val==8*a+8*i) by(nonlinear_arith) requires val==8*(a+i);
    assert(8*i<8*a) by(nonlinear_arith) requires i<a;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(val as int,(8*a) as int,1,(8*i) as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse((8*i) as int,8,i as int,0);
}

proof fn count_present(public:Public, target:Seq<u8>, pivot:nat, n:nat)
    requires fixed::standard_quotient(public), pivot < fixed::alphabet(),
        agrees(public,target,pivot), n <= fixed::alphabet(),
    ensures fiber(public,target,n) ==
        (if pivot < n {1nat} else {0nat}) +
        (if pivot <= fixed::offset() && fixed::offset()-pivot < n {1nat} else {0nat}),
    decreases n,
{
    fixed::constants();
    if n>0 {
        let k=(n-1) as nat;
        count_present(public,target,pivot,k);
        fixed::classify(pivot,k);
        assert(agrees(public,target,k) == (pivot==k || pivot+k==fixed::offset()));
        assert(pivot!=k || pivot+k!=fixed::offset()) by {
            if pivot==k && pivot+k==fixed::offset(){
                assert((pivot*2)%2==0) by (nonlinear_arith);
            }
        }
    }
}

proof fn count_absent(public:Public,target:Seq<u8>,n:nat)
    requires forall|i:nat| i<n ==> !#[trigger] agrees(public,target,i),
    ensures fiber(public,target,n)==0,
    decreases n,
{
    if n>0 { let i=(n-1) as nat; count_absent(public,target,i); assert(!agrees(public,target,i)); }
}

// A fixed target may be any byte sequence, including one outside the image.
pub proof fn one_draw(public:Public,target:Seq<u8>)
    requires fixed::standard_quotient(public),
    ensures fiber(public,target,fixed::alphabet())<=2,
        (fiber(public,target,fixed::alphabet())==0) ==
            !(exists|i:nat| i<fixed::alphabet() && #[trigger] agrees(public,target,i)),
{
    if exists|i:nat| i<fixed::alphabet() && #[trigger] agrees(public,target,i) {
        let pivot=choose|i:nat| i<fixed::alphabet() && #[trigger] agrees(public,target,i);
        count_present(public,target,pivot,fixed::alphabet());
    } else {count_absent(public,target,fixed::alphabet());}
}

// All continuations of a reached history have equal mass. Stopping before a
// fresh draw discards its whole cylinder. A hit credits all unused suffixes.
pub open spec fn wins(public:Public,target:Seq<u8>,run:Policy,publish:Policy,history:Seq<nat>,q:nat)->nat
    decreases q,0nat,0nat,
{
    if q==0 || !run(history) {0}
    else {row(public,target,run,publish,history,(q-1) as nat,fixed::alphabet())}
}
pub open spec fn row(public:Public,target:Seq<u8>,run:Policy,publish:Policy,history:Seq<nat>,r:nat,n:nat)->nat
    decreases r,1nat,n,
{
    if n==0 {0}
    else {
        let x=(n-1) as nat;
        row(public,target,run,publish,history,r,x) +
            if agrees(public,target,x) && publish(history.push(x)) {fair::power(fixed::alphabet(),r)}
            else {wins(public,target,run,publish,history.push(x),r)}
    }
}

proof fn one_row(public:Public,target:Seq<u8>,run:Policy,publish:Policy,h:Seq<nat>,n:nat,show:bool)
    requires forall|i:nat| i<n ==> #[trigger] publish(h.push(i))==show,
    ensures row(public,target,run,publish,h,0,n) == if show {fiber(public,target,n)} else {0nat},
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        one_row(public,target,run,publish,h,i,show);
        assert(publish(h.push(i))==show);
        assert(wins(public,target,run,publish,h.push(i),0)==0);
        assert(fair::power(fixed::alphabet(),0)==1);
        let step=if agrees(public,target,i) && show {1nat} else {0nat};
        assert(row(public,target,run,publish,h,0,n)==row(public,target,run,publish,h,0,i)+step);
    }
}

pub proof fn single_attempt(public:Public,target:Seq<u8>,run:Policy,publish:Policy,h:Seq<nat>,show:bool)
    requires forall|i:nat| i<fixed::alphabet() ==> #[trigger] publish(h.push(i))==show,
    ensures wins(public,target,run,publish,h,1)==if run(h) && show {fiber(public,target,fixed::alphabet())} else {0nat},
{ one_row(public,target,run,publish,h,fixed::alphabet(),show); }

pub open spec fn charge(k:nat,q:nat)->nat
    decreases q,
{
    if q==0 {0} else {
        let r=(q-1) as nat;
        k*fair::power(fixed::alphabet(),r) + fixed::alphabet()*charge(k,r)
    }
}

proof fn bounds(public:Public,target:Seq<u8>,run:Policy,publish:Policy,h:Seq<nat>,q:nat)
    ensures wins(public,target,run,publish,h,q) <= fair::power(fixed::alphabet(),q),
        wins(public,target,run,publish,h,q) <= charge(fiber(public,target,fixed::alphabet()),q),
    decreases q,0nat,0nat,
{
    if q>0 && run(h) {
        let r=(q-1) as nat;
        rows_bound(public,target,run,publish,h,r,fixed::alphabet());
    }
}

proof fn rows_bound(public:Public,target:Seq<u8>,run:Policy,publish:Policy,h:Seq<nat>,r:nat,n:nat)
    requires n<=fixed::alphabet(),
    ensures row(public,target,run,publish,h,r,n) <= n*fair::power(fixed::alphabet(),r),
        row(public,target,run,publish,h,r,n) <= fiber(public,target,n)*fair::power(fixed::alphabet(),r)
            + n*charge(fiber(public,target,fixed::alphabet()),r),
    decreases r,1nat,n,
{
    if n>0 {
        let i=(n-1) as nat;
        rows_bound(public,target,run,publish,h,r,i);
        let units=fair::power(fixed::alphabet(),r);
        let budget=charge(fiber(public,target,fixed::alphabet()),r);
        let hits=fiber(public,target,i);
        assert(n*units==i*units+units) by(nonlinear_arith) requires n==i+1;
        assert(n*budget==i*budget+budget) by(nonlinear_arith) requires n==i+1;
        if agrees(public,target,i) {assert((hits+1)*units==hits*units+units) by(nonlinear_arith);}
        if !(agrees(public,target,i) && publish(h.push(i))) {bounds(public,target,run,publish,h.push(i),r);}
    }
}

proof fn charge_formula(k:nat,q:nat)
    ensures q==0 ==> charge(k,q)==0,
        q>0 ==> charge(k,q)==q*k*fair::power(fixed::alphabet(),(q-1) as nat),
    decreases q,
{
    if q>0 {
        let r=(q-1) as nat;
        charge_formula(k,r);
        let a=fixed::alphabet();
        assert(charge(k,q)==k*fair::power(a,r)+a*charge(k,r));
        if r>0 {
            let tail=fair::power(a,(r-1) as nat);
            assert(fair::power(a,r)==a*tail);
            assert(charge(k,r)==r*k*tail);
            assert(charge(k,q)==q*k*fair::power(a,r)) by(nonlinear_arith)
                requires charge(k,q)==k*fair::power(a,r)+a*charge(k,r),
                    charge(k,r)==r*k*tail, fair::power(a,r)==a*tail, q==r+1;
        } else {
            assert(fair::power(a,0)==1);
            assert(charge(k,r)==0 && q==1);
            assert(charge(k,q)==q*k*fair::power(a,r)) by(nonlinear_arith)
                requires charge(k,q)==k*fair::power(a,r)+a*charge(k,r),
                    charge(k,r)==0, q==1, fair::power(a,r)==1;
        }
    }
}

pub proof fn bounded_attempts(public:Public,target:Seq<u8>,run:Policy,publish:Policy,history:Seq<nat>,q:nat)
    requires fixed::standard_quotient(public),
    ensures ({
        let mass=wins(public,target,run,publish,history,q);let a=fixed::alphabet();
        &&& mass<=fair::power(a,q)
        &&& (q==0 || !run(history) || fiber(public,target,a)==0) ==> mass==0
        &&& q>0 ==> mass<=q*fiber(public,target,a)*fair::power(a,(q-1) as nat)
        &&& q>0 ==> mass<=2*q*fair::power(a,(q-1) as nat)
    }),
{
    let a=fixed::alphabet();let k=fiber(public,target,a);
    one_draw(public,target);
    bounds(public,target,run,publish,history,q);charge_formula(k,q);
    let rest=fair::power(a,(q-1) as nat);
    assert(q*k*rest<=2*q*rest) by(nonlinear_arith) requires k<=2;
}

// Uniform independent native-valued pairs have an exact bijection: N
// equal-index pairs and c+1 additional sign-alias pairs.
pub proof fn pair_coordinates(public:Public)
    requires fixed::standard_quotient(public),
    ensures
        forall|i:nat,j:nat| i<fixed::alphabet() && j<fixed::alphabet() &&
            public(fixed::encode(i))==public(fixed::encode(j)) ==>
            (#[trigger] fixed::pair_code(i,j))<fixed::aliases() &&
                fixed::pair_at(fixed::pair_code(i,j))==(i,j),
        forall|c:nat| c<fixed::aliases() ==> ({
            let (i,j)=#[trigger] fixed::pair_at(c);
            &&& i<fixed::alphabet() && j<fixed::alphabet()
            &&& public(fixed::encode(i))==public(fixed::encode(j))
            &&& fixed::pair_code(i,j)==c
        }),
{
    assert forall|i:nat,j:nat| i<fixed::alphabet() && j<fixed::alphabet() &&
        public(fixed::encode(i))==public(fixed::encode(j)) implies
        (#[trigger] fixed::pair_code(i,j))<fixed::aliases() && fixed::pair_at(fixed::pair_code(i,j))==(i,j)
    by { fixed::pair_reverse(i,j); }
    assert forall|c:nat| c<fixed::aliases() implies ({
        let (i,j)=#[trigger] fixed::pair_at(c);
        &&& i<fixed::alphabet() && j<fixed::alphabet()
        &&& public(fixed::encode(i))==public(fixed::encode(j))
        &&& fixed::pair_code(i,j)==c
    }) by { fixed::pair_forward(c); }
}
// Both inputs come from the public transcript. decode checks the actual offer
// grammar before exposing its 32-byte key field.
pub fn public_equal(context:&[u8],encoded:&[u8])->(yes:bool)
    ensures yes==(offer::valid(encoded@) && encoded@.subrange(4,36)==context@),
{
    let key=match offer::decode(encoded){Some(o)=>o.key,None=>return false};
    if context.len()!=32 {return false;}
    for i in 0..32usize
        invariant context.len()==32, offer::valid(encoded@), encoded@.subrange(4,36)==key@, forall|j:int| 0<=j<i ==> context@[j]==key@[j],
    { if context[i]!=key[i]{return false;} }
    assert(context@ =~= key@);
    true
}

// This treats an actually formed, authorized context offer as the comparison
// experiment; no assumption is made about the representation of a CV element.
pub proof fn diagnostic_gap(public:Public,bytes:Seq<u8>,formed:offer::Offer,announced:Seq<u8>,
    run:Policy,publish:Policy,history:Seq<nat>,q:nat)
    requires fixed::standard_quotient(public), offer::matches_offer(bytes,formed), formed.key@==announced,
    ensures ({
        let denom=fair::power(fixed::alphabet(),q);
        let mass=wins(public,announced,run,publish,history,q);
        let gap=(denom-mass) as nat;
        &&& offer::valid(bytes) && bytes.subrange(4,36)==announced
        &&& mass+gap==denom
        &&& q==0 ==> gap==1
        &&& q>0 ==> gap+2*q*fair::power(fixed::alphabet(),(q-1) as nat)>=denom
    }),
{ bounded_attempts(public,announced,run,publish,history,q); }

}
