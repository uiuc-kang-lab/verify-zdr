//! Finite counts for the standard fixed-base X25519 sign quotient.
use crate::{challenge_sampling as finite, entropy_clamping as clamp, entropy_sampling as fill, noise_encoding};
use crate::{binding_monitor as monitor, nitro_client::{Authority, Initiator},
    receipt_attempts::ApprovalRecord, receipt_gate};
use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse};

verus! {

/// Cardinality of the clamped scalar interval, and the offset in the subgroup order.
pub open spec fn alphabet() -> nat { 42535295865117307932921825928971026432nat*85070591730234615865843651857942052864nat }
pub open spec fn offset() -> nat { 27742317777372353535851937790883648493 }
pub open spec fn order() -> nat { 2 * alphabet() + offset() }
pub open spec fn middle_radix() -> nat { finite::power(256,30) }

pub proof fn constants()
    ensures alphabet()==clamp::scalar_alphabet(), alphabet()==32*middle_radix()*64,
        order()==finite::power(2,252)+offset(), offset()+1<alphabet(), offset()%2==1,
{
    assert(alphabet()==clamp::scalar_alphabet()) by(compute);
    assert(alphabet()==32*middle_radix()*64) by(compute);
    assert(order()==finite::power(2,252)+offset()) by(compute);
}

pub open spec fn middle(s:Seq<u8>) -> nat {
    finite::rank(s.subrange(1,31).reverse())
}

/// Value of the 32 bytes interpreted in RFC 7748 little-endian order.
pub open spec fn scalar(s:Seq<u8>) -> nat {
    s[0] as nat + 256*middle(s) + 256*middle_radix()*(s[31] as nat)
}

proof fn concatenate(a:Seq<u8>,b:Seq<u8>)
    ensures finite::rank(a+b)==finite::power(256,b.len())*finite::rank(a)+finite::rank(b),
    decreases b.len(),
{
    if b.len()==0 {
        assert(a+b =~= a);
        assert(finite::rank(b)==0);
        assert(finite::power(256,0)==1);
    } else {
        let t=b.drop_last();
        concatenate(a,t);
        assert((a+b).drop_last() =~= a+t);
        assert((a+b).last()==b.last());
        assert(finite::power(256,b.len())==256*finite::power(256,t.len()));
        let r=finite::rank(a);
        let e=finite::power(256,t.len());
        let x=finite::rank(t);
        let v=b.last() as nat;
        assert(finite::rank(a+b)==256*finite::rank(a+t)+v);
        assert(finite::rank(b)==256*x+v);
        assert(256*(e*r+x)+v==(256*e)*r+(256*x+v)) by(nonlinear_arith);
    }
}

pub proof fn little_endian(s:Seq<u8>)
    requires s.len()==32,
    ensures scalar(s)==finite::rank(s.reverse()),
{
    let b=s.subrange(1,31).reverse();
    let h=seq![s[31]];
    let a=h+b;
    concatenate(h,b);
    assert(a.push(s[0]) =~= s.reverse());
    assert(s.reverse().drop_last() =~= a);
    assert(h.drop_last() =~= Seq::empty());
    assert(h.len()==1 && h.last()==s[31] && finite::rank(h.drop_last())==0);
    assert(finite::rank(h)==s[31] as nat) by {reveal_with_fuel(finite::rank,2);}
    assert(b.len()==30);
    assert(256*(middle_radix()*(s[31] as nat))==
           (256*middle_radix())*(s[31] as nat)) by(nonlinear_arith);
}

pub open spec fn index(s:Seq<u8>) -> nat {
    (s[0] as nat)/8 + 32*middle(s) + 32*middle_radix()*((s[31] as nat-64) as nat)
}

pub open spec fn encode(k:nat) -> Seq<u8> {
    let m=middle_radix();
    seq![(8*(k%32)) as u8] + finite::bytes((k/32)%m,30).reverse()
        + seq![(64+(k/32)/m) as u8]
}

proof fn edge_bits(lo:u8,hi:u8)
    ensures (lo&7u8==0)==(lo%8u8==0), (hi&192u8==64u8)==(64<=hi<128),
{
    assert((lo&7u8==0)==(lo%8u8==0)) by(bit_vector);
    assert((hi&192u8==64u8)==(64<=hi<128)) by(bit_vector);
}

proof fn reverse_twice(v:Seq<u8>)
    ensures v.reverse().reverse()==v,
{ assert(v.reverse().reverse() =~= v); }

pub proof fn decode_index(k:nat)
    requires k<alphabet(),
    ensures noise_encoding::clamped(encode(k)), index(encode(k))==k,
        scalar(encode(k))==8*(alphabet()+k),
{
    constants();
    let m=middle_radix();
    assert(m==1329227995784915872903807060280344576nat*1329227995784915872903807060280344576nat) by(compute);
    let l=k%32; let t=k/32; let z=t%m; let h=t/m;
    lemma_fundamental_div_mod(k as int,32);
    lemma_fundamental_div_mod(t as int,m as int);
    assert(k==32*t+l && t==m*h+z);
    assert(h<64);
    let b=finite::bytes(z,30).reverse();
    finite::rank_roundtrip(z,30);
    reverse_twice(finite::bytes(z,30));
    assert(b.len()==30);
    let s=encode(k);
    assert(s.subrange(1,31) =~= b);
    assert(s[0]==(8*l) as u8 && s[31]==(64+h) as u8);
    assert(h<64);
    edge_bits(s[0],s[31]);
    assert(s[0] as nat==8*l && s[31] as nat==64+h);
    assert(middle(s)==z);
    assert(index(s)==l+32*z+32*m*h);
    assert(index(s)==k) by(nonlinear_arith) requires index(s)==l+32*z+32*m*h, k==32*t+l,t==m*h+z;
    assert(scalar(s)==8*(alphabet()+k)) by(nonlinear_arith)
        requires scalar(s)==8*l+256*z+256*m*(64+h),alphabet()==32*m*64,k==32*t+l,t==m*h+z;
}

pub proof fn encode_index(s:Seq<u8>)
    requires noise_encoding::clamped(s),
    ensures index(s)<alphabet(), encode(index(s))==s,
        scalar(s)==8*(alphabet()+index(s)),
{
    constants();
    let m=middle_radix();
    assert(m==1329227995784915872903807060280344576nat*1329227995784915872903807060280344576nat) by(compute);
    let lo=s[0]; let hi=s[31]; let z=middle(s);
    edge_bits(lo,hi);
    let b=s.subrange(1,31);
    finite::byte_roundtrip(b.reverse());
    reverse_twice(b);
    let k=index(s);
    let h=(hi as nat-64) as nat;
    assert(z<m);
    let l=(lo as nat)/8;
    assert(k==32*(h*m+z)+l) by(nonlinear_arith) requires k==l+32*z+32*m*h;
    lemma_fundamental_div_mod_converse(k as int,32,(h*m+z) as int,l as int);
    lemma_fundamental_div_mod_converse((k/32) as int,m as int,h as int,z as int);
    assert(k%32==(lo as nat)/8);
    assert((k/32)%m==z && (k/32)/m==h);
    assert(encode(k) =~= s);
    decode_index(k);
}

pub open spec fn same_quotient(i:nat,j:nat) -> bool {
    let a=alphabet()+i; let b=alphabet()+j;
    a%order()==b%order() || (a+b)%order()==0
}

/// An explicit curve premise on the published encoding of a fixed-base result.
/// The point obtained by multiplying the base by eight has order order().
/// Montgomery u-coordinates identify the two signs.
pub open spec fn standard_quotient(public:spec_fn(Seq<u8>)->Seq<u8>) -> bool {
    forall|i:nat,j:nat| i<alphabet() && j<alphabet() ==>
        (#[trigger] public(encode(i))==#[trigger] public(encode(j)))==same_quotient(i,j)
}

pub proof fn classify(i:nat,j:nat)
    requires i<alphabet(),j<alphabet(),
    ensures same_quotient(i,j)==(i==j || i+j==offset()),
{
    let a=alphabet()+i; let b=alphabet()+j;
    assert(0<a<order() && 0<b<order());
    lemma_fundamental_div_mod_converse(a as int,order() as int,0,a as int);
    lemma_fundamental_div_mod_converse(b as int,order() as int,0,b as int);
    if a+b>=order() {
        lemma_fundamental_div_mod_converse((a+b) as int,order() as int,1,(a+b-order()) as int);
    } else {
        lemma_fundamental_div_mod_converse((a+b) as int,order() as int,0,(a+b) as int);
    }
}

pub open spec fn aliases() -> nat {alphabet()+offset()+1}

pub open spec fn pair_code(i:nat,j:nat) -> nat {
    if i==j {i} else {alphabet()+i}
}
pub open spec fn pair_at(k:nat) -> (nat,nat) {
    if k<alphabet() {(k,k)} else {
        let a=(k-alphabet()) as nat;
        (a,(offset()-a) as nat)
    }
}

pub proof fn pair_reverse(i:nat,j:nat)
    requires i<alphabet(),j<alphabet(),same_quotient(i,j),
    ensures pair_code(i,j)<aliases(),pair_at(pair_code(i,j))==(i,j),
{ classify(i,j); }

pub proof fn pair_forward(k:nat)
    requires k<aliases(),
    ensures ({let (i,j)=pair_at(k);
        &&& i<alphabet() && j<alphabet()
        &&& same_quotient(i,j)
        &&& pair_code(i,j)==k
    }),
{
    let (i,j)=pair_at(k);
    assert(i<alphabet() && j<alphabet());
    classify(i,j);
    if k>=alphabet() {assert(i!=j);}
}

pub open spec fn in_range(s:Seq<nat>) -> bool {
    forall|i:int| 0<=i<s.len() ==> #[trigger] s[i]<alphabet()
}

pub open spec fn tape_rank(s:Seq<nat>) -> nat
    decreases s.len(),
{ if s.len()==0 {0} else {alphabet()*tape_rank(s.drop_last())+s.last()} }

pub open spec fn tape_at(k:nat,n:nat) -> Seq<nat>
    decreases n,
{ if n==0 {Seq::empty()} else {tape_at(k/alphabet(),(n-1) as nat).push(k%alphabet())} }

proof fn rank_inverse(s:Seq<nat>)
    requires in_range(s),
    ensures tape_rank(s)<finite::power(alphabet(),s.len()),tape_at(tape_rank(s),s.len())==s,
    decreases s.len(),
{
    if s.len()>0 {
        let t=s.drop_last();
        assert(t.push(s.last()) =~= s);
        assert forall|i:int| 0<=i<t.len() implies #[trigger] t[i]<alphabet() by {assert(t[i]==s[i]);}
        rank_inverse(t);
        assert(s.last()<alphabet());
        assert(finite::power(alphabet(),s.len())==alphabet()*finite::power(alphabet(),t.len()));
    } else {assert(s =~= Seq::empty());}
}

pub open spec fn collides(public:spec_fn(Seq<u8>)->Seq<u8>,s:Seq<nat>) -> bool {
    exists|i:int,j:int| 0<=i<j<s.len() && public(encode(s[i]))==public(encode(s[j]))
}
pub open spec fn witness(public:spec_fn(Seq<u8>)->Seq<u8>,s:Seq<nat>) -> (int,int) {
    choose|p:(int,int)| 0<=p.0<p.1<s.len() && public(encode(s[p.0]))==public(encode(s[p.1]))
}

pub open spec fn position(i:nat,j:nat) -> nat {finite::pairs(j)+i}
proof fn pair_monotone(i:nat,j:nat)
    requires i<=j,
    ensures finite::pairs(i)<=finite::pairs(j),
    decreases j,
{ if i<j {pair_monotone(i,(j-1) as nat);} }

proof fn position_valid(i:nat,j:nat,q:nat)
    requires i<j<q,
    ensures position(i,j)<finite::pairs(q),
{ pair_monotone(j+1,q); assert(finite::pairs(j+1)==finite::pairs(j)+j); }

proof fn position_unique(i:nat,j:nat,x:nat,y:nat)
    requires i<j,x<y,position(i,j)==position(x,y),
    ensures i==x,j==y,
{
    if j<y {position_valid(i,j,y);} else if y<j {position_valid(x,y,j);}
}

pub open spec fn remaining(s:Seq<nat>,i:int,j:int) -> Seq<nat> {
    s.remove(j).remove(i)
}
proof fn remove_inverse(s:Seq<nat>,i:int)
    requires 0<=i<s.len(),
    ensures s.remove(i).insert(i,s[i])==s,
{assert(s.remove(i).insert(i,s[i]) =~= s);}

proof fn remaining_valid(s:Seq<nat>,i:int,j:int)
    requires in_range(s), 0<=i<j<s.len(),
    ensures in_range(remaining(s,i,j)), remaining(s,i,j).len()+2==s.len(),
        remaining(s,i,j).insert(i,s[i]).insert(j,s[j])==s,
{
    remove_inverse(s,j);
    remove_inverse(s.remove(j),i);
    let r=remaining(s,i,j);
    assert forall|k:int| 0<=k<r.len() implies #[trigger] r[k]<alphabet() by {
        let z=if k<i {k} else {k+1};
        let x=if z<j {z} else {z+1};
        assert(r[k]==s[x]);
    }
}

pub open spec fn bounded_events(q:nat) -> nat {
    finite::power(alphabet(),(q-2) as nat)*finite::pairs(q)*aliases()
}

pub proof fn normalize_bound(q:nat)
    requires q>=2,
    ensures 2*bounded_events(q)*alphabet()*alphabet()==q*(q-1)*aliases()*finite::power(alphabet(),q),
{
    let n=alphabet();
    let r=(q-2) as nat;
    let t=finite::power(n,r);
    let p=finite::pairs(q);
    finite::pairs_formula(q);
    assert(finite::power(n,q)==n*(n*t)) by {
        assert(finite::power(n,(q-1) as nat)==n*t);
    }
    assert(2*(t*p*aliases())*n*n==q*(q-1)*aliases()*(n*(n*t))) by(nonlinear_arith)
        requires 2*p==q*(q-1);
}

pub open spec fn collision_code(public:spec_fn(Seq<u8>)->Seq<u8>,s:Seq<nat>) -> nat {
    let (i,j)=witness(public,s);
    let row=tape_rank(remaining(s,i,j))*finite::pairs(s.len())+position(i as nat,j as nat);
    row*aliases()+pair_code(s[i],s[j])
}

pub(crate) proof fn pack(row:nat, rows:nat, digit:nat, radix:nat)
    requires row<rows,digit<radix,
    ensures row*radix+digit<rows*radix,(row*radix+digit)%radix==digit,
        (row*radix+digit)/radix==row,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        (row*radix+digit) as int,radix as int,row as int,digit as int);
    vstd::arithmetic::mul::lemma_mul_inequality((row+1) as int,rows as int,radix as int);
    assert((row+1)*radix==row*radix+radix) by(nonlinear_arith);
}

pub proof fn winning_coordinate(public:spec_fn(Seq<u8>)->Seq<u8>,s:Seq<nat>)
    requires standard_quotient(public),in_range(s),collides(public,s),
    ensures ({
        let q=s.len();
        let k=collision_code(public,s);
        let (i,j)=witness(public,s);
        &&& 0<=i<j<q
        &&& k<bounded_events(q)
        &&& (k/aliases())%finite::pairs(q)==position(i as nat,j as nat)
        &&& pair_at(k%aliases())==(s[i],s[j])
        &&& tape_at((k/aliases())/finite::pairs(q),(q-2) as nat)==remaining(s,i,j)
        &&& remaining(s,i,j).insert(i,s[i]).insert(j,s[j])==s
    }),
{
    let q=s.len();
    let (a,b)=choose|i:int,j:int| 0<=i<j<s.len() && public(encode(s[i]))==public(encode(s[j]));
    assert(exists|p:(int,int)| 0<=p.0<p.1<s.len() && public(encode(s[p.0]))==public(encode(s[p.1]))) by {
        let p=(a,b); assert(0<=p.0<p.1<s.len());
    }
    let (i,j)=witness(public,s);
    assert(same_quotient(s[i],s[j]));
    pair_reverse(s[i],s[j]);
    position_valid(i as nat,j as nat,q);
    remaining_valid(s,i,j);
    let rest=remaining(s,i,j);
    rank_inverse(rest);
    let rows=finite::power(alphabet(),(q-2) as nat);
    let p=position(i as nat,j as nat);
    pack(tape_rank(rest),rows,p,finite::pairs(q));
    pack(tape_rank(rest)*finite::pairs(q)+p,rows*finite::pairs(q),pair_code(s[i],s[j]),aliases());
}

pub proof fn winning_injection(public:spec_fn(Seq<u8>)->Seq<u8>,s:Seq<nat>,t:Seq<nat>)
    requires standard_quotient(public),in_range(s),in_range(t),s.len()==t.len(),
        collides(public,s),collides(public,t),collision_code(public,s)==collision_code(public,t),
    ensures s==t,
{
    winning_coordinate(public,s);
    winning_coordinate(public,t);
    let (i,j)=witness(public,s);
    let (x,y)=witness(public,t);
    position_unique(i as nat,j as nat,x as nat,y as nat);
}

pub open spec fn indices(flat:Seq<u8>,q:nat) -> Seq<nat>
    decreases q,
{ if q==0 {Seq::empty()} else {seq![index(flat.take(32))]+indices(flat.skip(32),(q-1) as nat)} }

pub open spec fn flatten(s:Seq<nat>) -> Seq<u8>
    decreases s.len(),
{ if s.len()==0 {Seq::empty()} else {encode(s[0])+flatten(s.skip(1))} }

proof fn encode_all(s:Seq<nat>)
    requires in_range(s),
    ensures clamp::valid(flatten(s),s.len()),indices(flatten(s),s.len())==s,
    decreases s.len(),
{
    if s.len()==0 {assert(s =~= Seq::empty());} else {
        let t=s.skip(1);
        assert forall|i:int| 0<=i<t.len() implies #[trigger] t[i]<alphabet() by {assert(t[i]==s[i+1]);}
        encode_all(t); decode_index(s[0]);
        let flat=flatten(s);
        assert(flat.take(32) =~= encode(s[0]));
        assert(flat.skip(32) =~= flatten(t));
        assert(seq![s[0]]+t =~= s);
    }
}

proof fn index_all(flat:Seq<u8>,q:nat)
    requires clamp::valid(flat,q),
    ensures indices(flat,q).len()==q,in_range(indices(flat,q)),flatten(indices(flat,q))==flat,
    decreases q,
{
    if q==0 {assert(flat =~= Seq::empty());} else {
        let rest=indices(flat.skip(32),(q-1) as nat);
        index_all(flat.skip(32),(q-1) as nat); encode_index(flat.take(32));
        let s=indices(flat,q);
        assert(s.skip(1) =~= rest);
        assert(flat.take(32)+flat.skip(32) =~= flat);
        assert forall|i:int| 0<=i<s.len() implies #[trigger] s[i]<alphabet() by {
            if i>0 {assert(s[i]==rest[i-1]);}
        }
    }
}

pub proof fn scalar_at(flat:Seq<u8>,q:nat,i:int)
    requires clamp::valid(flat,q),0<=i<q,
    ensures encode(indices(flat,q)[i])==flat.subrange(32*i,32*(i+1)),
    decreases q,
{
    index_all(flat,q);
    if i==0 {
        encode_index(flat.take(32));
        assert(indices(flat,q)[0]==index(flat.take(32)));
        assert(flat.take(32) =~= flat.subrange(0,32));
    }
    else {
        let t=flat.skip(32);
        scalar_at(t,(q-1) as nat,i-1);
        index_all(t,(q-1) as nat);
        assert(indices(flat,q)[i]==indices(t,(q-1) as nat)[i-1]);
        assert(t.subrange(32*(i-1),32*i) =~= flat.subrange(32*i,32*(i+1)));
    }
}

pub open spec fn sampled(extra:Seq<nat>,raw:Seq<u8>) -> Seq<nat> {
    indices(clamp::clamp_all(fill::selected(extra,raw),extra.len()),extra.len())
}
pub open spec fn raw_coordinates(public:spec_fn(Seq<u8>)->Seq<u8>,extra:Seq<nat>,raw:Seq<u8>)
    -> (nat,nat,nat)
{
    (collision_code(public,sampled(extra,raw)),
     clamp::mask_index(fill::selected(extra,raw),extra.len()),fill::index(extra,raw))
}

/// For any public success and overshoot schedule, inject every winning raw
/// device tape into a bounded collision coordinate and the two discarded indices.
pub proof fn raw_bound(public:spec_fn(Seq<u8>)->Seq<u8>,extra:Seq<nat>,raw:Seq<u8>)
    requires standard_quotient(public),raw.len()==fill::size(extra),collides(public,sampled(extra,raw)),
    ensures ({
        let q=extra.len();
        let (k,bits,rest)=raw_coordinates(public,extra,raw);
        let s=sampled(extra,raw);
        &&& s.len()==q && in_range(s)
        &&& k<bounded_events(q)
        &&& bits<finite::power(32,q)
        &&& rest<finite::power(256,fill::surplus(extra))
        &&& fill::tape(extra,clamp::restore_all(flatten(s),q,bits),rest)==raw
        &&& finite::power(256,fill::size(extra))==
              (finite::power(256,fill::surplus(extra))*finite::power(32,q))*finite::power(alphabet(),q)
    }),
{
    let q=extra.len();
    clamp::clamped_fiber_reverse(extra,raw);
    index_all(clamp::clamp_all(fill::selected(extra,raw),q),q);
    winning_coordinate(public,sampled(extra,raw));
    clamp::denominator(extra);constants();
}

pub open spec fn sampled_bytes(extra:Seq<nat>,raw:Seq<u8>,i:int) -> Seq<u8> {
    clamp::clamp_all(fill::selected(extra,raw),extra.len()).subrange(32*i,32*(i+1))
}

pub proof fn observed_repeat(public:spec_fn(Seq<u8>)->Seq<u8>,extra:Seq<nat>,raw:Seq<u8>,i:int,j:int)
    requires standard_quotient(public),raw.len()==fill::size(extra),0<=i<j<extra.len(),
        public(sampled_bytes(extra,raw,i))==public(sampled_bytes(extra,raw,j)),
    ensures collides(public,sampled(extra,raw)),raw_coordinates(public,extra,raw).0<bounded_events(extra.len()),
{
    let q=extra.len();
    let flat=clamp::clamp_all(fill::selected(extra,raw),q);
    clamp::clamped_fiber_reverse(extra,raw);
    index_all(flat,q); scalar_at(flat,q,i); scalar_at(flat,q,j);
    let s=sampled(extra,raw);
    assert(public(encode(s[i]))==public(encode(s[j])));
    assert(collides(public,s));
    raw_bound(public,extra,raw);
}

pub proof fn raw_injection(public:spec_fn(Seq<u8>)->Seq<u8>,extra:Seq<nat>,a:Seq<u8>,b:Seq<u8>)
    requires standard_quotient(public),a.len()==fill::size(extra),b.len()==fill::size(extra),
        collides(public,sampled(extra,a)),collides(public,sampled(extra,b)),
        raw_coordinates(public,extra,a)==raw_coordinates(public,extra,b),
    ensures a==b,
{
    raw_bound(public,extra,a);raw_bound(public,extra,b);
    winning_injection(public,sampled(extra,a),sampled(extra,b));
}

/// Each monitored epoch names the successful responder-key draw that supplied
/// its recorded public bytes. Epoch order can differ from draw order.
pub open spec fn epoch_draws(public:spec_fn(Seq<u8>)->Seq<u8>,extra:Seq<nat>,raw:Seq<u8>,
    c:ApprovalRecord,draws:Seq<nat>) -> bool
{
    &&& draws.len()==c.log.len()
    &&& forall|i:int| 0<=i<c.log.len() ==> (
        #[trigger] draws[i]<extra.len()
        && c.log[i].key@==public(sampled_bytes(extra,raw,draws[i] as int)))
}

/// The owning epoch and another epoch with the approved key were enrolled
/// from the same draw. Such reuse can occur with a single random sample.
pub open spec fn reused_draw(c:ApprovalRecord,draws:Seq<nat>) -> bool {
    exists|i:int,j:int| 0<=i<c.log.len() && 0<=j<c.log.len() && i!=j
        && #[trigger] receipt_gate::owner(c.log[i],c.challenge,c.approval)
        && #[trigger] c.log[j].key@==c.approval.key@ && draws[i]==draws[j]
}

pub proof fn monitored_reuse(public:spec_fn(Seq<u8>)->Seq<u8>,extra:Seq<nat>,raw:Seq<u8>,
    c:ApprovalRecord,draws:Seq<nat>)
    requires standard_quotient(public),raw.len()==fill::size(extra),epoch_draws(public,extra,raw,c,draws),
        receipt_gate::reused_key(c.log,c.challenge,c.approval),
    ensures reused_draw(c,draws) || collides(public,sampled(extra,raw)),
{
    let (i,j)=choose|i:int,j:int| 0<=i<c.log.len() && 0<=j<c.log.len() && i!=j
        && #[trigger] receipt_gate::owner(c.log[i],c.challenge,c.approval)
        && #[trigger] c.log[j].key@==c.approval.key@;
    let a=draws[i] as int;
    let b=draws[j] as int;
    if a==b {
        assert(reused_draw(c,draws));
    } else if a<b {
        observed_repeat(public,extra,raw,a,b);
    } else {
        observed_repeat(public,extra,raw,b,a);
    }
}

/// A receipt classified by the actual attestation monitor gives either a
/// repeated enrollment or a bounded, reconstructible coordinate of its tape.
pub proof fn classified_reuse<A:Authority,N:Initiator>(public:spec_fn(Seq<u8>)->Seq<u8>,
    extra:Seq<nat>,raw:Seq<u8>,c:ApprovalRecord,draws:Seq<nat>,audit:monitor::Audit)
    requires standard_quotient(public),raw.len()==fill::size(extra),epoch_draws(public,extra,raw,c,draws),
        monitor::checked::<A,N>(c,audit),monitor::select::<A,N>(c,audit) is KeyReuse,
    ensures reused_draw(c,draws) || ({
        let (k,bits,rest)=raw_coordinates(public,extra,raw);
        &&& k<bounded_events(extra.len())
        &&& bits<finite::power(32,extra.len())
        &&& rest<finite::power(256,fill::surplus(extra))
        &&& fill::tape(extra,clamp::restore_all(flatten(sampled(extra,raw)),extra.len(),bits),rest)==raw
    }),
{
    monitor::classify::<A,N>(c,audit);
    monitored_reuse(public,extra,raw,c,draws);
    if !reused_draw(c,draws) {raw_bound(public,extra,raw);}
}

/// The two histories may choose different receipts and different epoch maps.
/// At a fixed public fill schedule the collision coordinate still identifies
/// the raw tape uniquely.
pub proof fn monitored_injection(public:spec_fn(Seq<u8>)->Seq<u8>,extra:Seq<nat>,first_tape:Seq<u8>,second_tape:Seq<u8>,
    first:ApprovalRecord,second:ApprovalRecord,first_draws:Seq<nat>,second_draws:Seq<nat>)
    requires standard_quotient(public),first_tape.len()==fill::size(extra),second_tape.len()==fill::size(extra),
        epoch_draws(public,extra,first_tape,first,first_draws),epoch_draws(public,extra,second_tape,second,second_draws),
        receipt_gate::reused_key(first.log,first.challenge,first.approval),!reused_draw(first,first_draws),
        receipt_gate::reused_key(second.log,second.challenge,second.approval),!reused_draw(second,second_draws),
        raw_coordinates(public,extra,first_tape)==raw_coordinates(public,extra,second_tape),
    ensures first_tape==second_tape,
{
    monitored_reuse(public,extra,first_tape,first,first_draws);
    monitored_reuse(public,extra,second_tape,second,second_draws);
    raw_injection(public,extra,first_tape,second_tape);
}

/// At two draws every coordinate in the counted rectangle has a winning tape.
pub proof fn two_draw_exact(public:spec_fn(Seq<u8>)->Seq<u8>,extra:Seq<nat>,k:nat,bits:nat,rest:nat)
    requires standard_quotient(public),extra.len()==2,k<aliases(),bits<finite::power(32,2),
        rest<finite::power(256,fill::surplus(extra)),
    ensures ({
        let (i,j)=pair_at(k);
        let s=seq![i,j];
        let raw=fill::tape(extra,clamp::restore_all(flatten(s),2,bits),rest);
        &&& raw.len()==fill::size(extra) && sampled(extra,raw)==s
        &&& collides(public,s)
        &&& raw_coordinates(public,extra,raw)==(k,bits,rest)
        &&& bounded_events(2)==aliases()
    }),
{
    pair_forward(k);
    let (i,j)=pair_at(k);
    let s=seq![i,j];
    assert forall|z:int| 0<=z<s.len() implies #[trigger] s[z]<alphabet() by {
        if z==0 {assert(s[z]==i);} else {assert(s[z]==j);}
    }
    encode_all(s);
    clamp::clamped_fiber_forward(extra,flatten(s),rest,bits);
    assert(public(encode(s[0]))==public(encode(s[1])));
    assert(collides(public,s)) by {assert(0int<=0<1<s.len());}
    winning_coordinate(public,s);
    let (a,b)=witness(public,s);
    assert(a==0 && b==1);
    assert(remaining(s,a,b) =~= Seq::empty());
    assert(finite::pairs(2)==1) by(compute);
    assert(finite::pairs(1)==0) by(compute);
    assert(finite::power(alphabet(),0)==1);
    assert(tape_rank(remaining(s,a,b))==0);
    assert(position(a as nat,b as nat)==0);
    assert(pair_code(s[a],s[b])==k);
    assert(s.len()==2);
    assert(tape_rank(remaining(s,a,b))*finite::pairs(s.len())+position(a as nat,b as nat)==0);
    assert(0nat*aliases()==0) by(nonlinear_arith);
    assert(collision_code(public,s)==k) by {reveal(collision_code);}
    let raw=fill::tape(extra,clamp::restore_all(flatten(s),2,bits),rest);
    assert(sampled(extra,raw)==s);
    assert(raw_coordinates(public,extra,raw)==(k,bits,rest));
    assert(bounded_events(2)==aliases()) by(compute);
}

}
