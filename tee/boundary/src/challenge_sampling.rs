//! Finite counting for independent uniform raw 32-byte challenge draws.
use vstd::prelude::*;
use vstd::arithmetic::mul::*;
verus! {
pub open spec fn power(base:nat,n:nat)->nat
    decreases n,
{if n==0 {1} else {base*power(base,(n-1) as nat)}}
pub open spec fn pairs(n:nat)->nat
    decreases n,
{if n==0 {0} else {pairs((n-1) as nat)+(n-1) as nat}}
pub proof fn pairs_formula(n:nat)
    ensures 2*pairs(n)==n*(n-1),
    decreases n,
{if n==0 {assert(n*(n-1)==0) by(nonlinear_arith) requires n==0;} else {
  let k=(n-1) as nat;pairs_formula(k);
  assert(pairs(n)==pairs(k)+k);
  assert(2*pairs(n)==n*(n-1)) by(nonlinear_arith)
    requires n==k+1,2*pairs(k)==k*(k-1),pairs(n)==pairs(k)+k;
}}
pub open spec fn sum(n:nat,f:spec_fn(nat)->nat)->nat
    decreases n,
{if n==0 {0} else {sum((n-1) as nat,f)+f((n-1) as nat)}}
pub open spec fn hit(s:Seq<nat>,x:nat)->bool {s.contains(x)}
pub open spec fn repeats(s:Seq<nat>)->bool {exists|i:int,j:int| 0<=i<j<s.len() && s[i]==s[j]}
/// Count all winning continuations, one unit of mass for each completed tape.
/// A row enumerates every possible next draw exactly once, including repeats.
pub open spec fn wins(m:nat,s:Seq<nat>,q:nat)->nat
    decreases q,0nat,0nat,
{if q==0 {if repeats(s) {1} else {0}} else {row(m,s,(q-1) as nat,m)}}
pub open spec fn row(m:nat,s:Seq<nat>,r:nat,n:nat)->nat
    decreases r,1nat,n,
{if n==0 {0} else {row(m,s,r,(n-1) as nat)+wins(m,s.push((n-1) as nat),r)}}
proof fn row_sum(m:nat,s:Seq<nat>,r:nat,n:nat,f:spec_fn(nat)->nat)
    requires forall|x:nat| #[trigger] f(x)==wins(m,s.push(x),r),
    ensures row(m,s,r,n)==sum(n,f),
    decreases n,
{if n>0 {let k=(n-1) as nat;row_sum(m,s,r,k,f);assert(f(k)==wins(m,s.push(k),r));}}
proof fn branch(m:nat,s:Seq<nat>,q:nat,f:spec_fn(nat)->nat)
    requires q>0,forall|x:nat| #[trigger] f(x)==wins(m,s.push(x),(q-1) as nat),
    ensures wins(m,s,q)==sum(m,f),
{row_sum(m,s,(q-1) as nat,m,f);}
proof fn pushed(s:Seq<nat>,x:nat)
    ensures repeats(s.push(x))==(repeats(s)||hit(s,x)),
{
    let a=s.push(x);
    if repeats(a) {
        let (i,j)=choose|i:int,j:int| 0<=i<j<a.len() && a[i]==a[j];
        if j==s.len() {assert(s[i]==x);} else {assert(s[i]==s[j]);}
    }
    if hit(s,x) {let i=choose|i:int| 0<=i<s.len() && s[i]==x;assert(a[i]==a[s.len() as int]);}
    if repeats(s) {let (i,j)=choose|i:int,j:int| 0<=i<j<s.len() && s[i]==s[j];assert(a[i]==a[j]);}
}
pub open spec fn hits(n:nat,s:Seq<nat>)->nat {sum(n,|x:nat| if hit(s,x) {1nat} else {0nat})}
proof fn extra(n:nat,s:Seq<nat>,y:nat)
    ensures hits(n,s.push(y)) <= hits(n,s)+if y<n {1nat} else {0nat},
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;extra(k,s,y);
        assert(hit(s.push(y),k)==(hit(s,k)||k==y)) by {
            if hit(s.push(y),k) {let i=choose|i:int| 0<=i<s.push(y).len() && s.push(y)[i]==k;
                if i<s.len() {assert(s[i]==k);}}
            if k==y {assert(s.push(y)[s.len() as int]==k);}
            if hit(s,k) {let i=choose|i:int| 0<=i<s.len() && s[i]==k;assert(s.push(y)[i]==k);}
        }
    }
}
proof fn zero_hits(n:nat)
    ensures hits(n,Seq::empty())==0,
    decreases n,
{if n>0 {zero_hits((n-1) as nat);}}
proof fn hit_bound(n:nat,s:Seq<nat>)
    ensures hits(n,s)<=s.len(),
    decreases s.len(),
{if s.len()==0 {assert(s =~= Seq::empty());zero_hits(n);}
 else {let a=s.drop_last();assert(a.push(s.last()) =~= s);hit_bound(n,a);extra(n,a,s.last());}}

proof fn sum_bound(n:nat,f:spec_fn(nat)->nat,v:nat)
    requires forall|i:nat| i<n ==> #[trigger] f(i)<=v,
    ensures sum(n,f)<=n*v,
    decreases n,
{if n>0 {let k=(n-1) as nat;sum_bound(k,f,v);assert(n*v==k*v+v) by(nonlinear_arith) requires k+1==n;}}
proof fn all_mass(m:nat,s:Seq<nat>,q:nat)
    ensures wins(m,s,q)<=power(m,q),
    decreases q,
{if q>0 {let r=(q-1) as nat;let f=|i:nat| wins(m,s.push(i),r);
assert forall|i:nat| i<m implies #[trigger] f(i)<=power(m,r) by {all_mass(m,s.push(i),r);}
sum_bound(m,f,power(m,r));
assert(power(m,q)==m*power(m,r));branch(m,s,q,f);
} else {assert(wins(m,s,q)<=1);assert(power(m,q)==1);}}

proof fn sum_risk(n:nat,m:nat,s:Seq<nat>,f:spec_fn(nat)->nat,v:nat,b:nat)
    requires forall|i:nat| i<n ==> m*(#[trigger] f(i)) <= b*v + (if hit(s,i) {m*v} else {0nat}),
    ensures m*sum(n,f)<=n*b*v + hits(n,s)*m*v,
    decreases n,
{
    if n==0 {assert(hits(n,s)==0);assert(sum(n,f)==0);
        assert(m*sum(n,f)<=n*b*v+hits(n,s)*m*v) by(nonlinear_arith) requires n==0,hits(n,s)==0,sum(n,f)==0;
    }else {
        let k=(n-1) as nat;sum_risk(k,m,s,f,v,b);
        let h=if hit(s,k) {1nat} else {0nat};
        assert(m*f(k)<=b*v+h*m*v);
        assert(hits(n,s)==hits(k,s)+h);
        assert(sum(n,f)==sum(k,f)+f(k));
        assert(m*sum(n,f)==m*sum(k,f)+m*f(k)) by(nonlinear_arith)
            requires sum(n,f)==sum(k,f)+f(k);
        assert(n*b*v==k*b*v+b*v) by(nonlinear_arith) requires n==k+1;
        assert(hits(n,s)*m*v==hits(k,s)*m*v+h*m*v) by(nonlinear_arith) requires hits(n,s)==hits(k,s)+h;
    }
}
/// At most one newly colliding symbol exists per previous distinct draw.
/// Count each remaining row even when a collision has already occurred.
proof fn conditional(m:nat,s:Seq<nat>,q:nat)
    requires !repeats(s),
    ensures m*wins(m,s,q)<=(q*s.len()+pairs(q))*power(m,q),
    decreases q,
{
    if q==0 {
       assert(wins(m,s,q)==0);assert(pairs(q)==0);
       assert(m*wins(m,s,q)<=(q*s.len()+pairs(q))*power(m,q)) by(nonlinear_arith) requires wins(m,s,q)==0;
    } else {
        let r=(q-1) as nat;let v=power(m,r);let b=r*(s.len()+1)+pairs(r);
        let f=|x:nat| wins(m,s.push(x),r);
        assert forall|x:nat| x<m implies m*(#[trigger] f(x)) <= b*v + (if hit(s,x) {m*v} else {0nat}) by {
            pushed(s,x);
            if hit(s,x) {all_mass(m,s.push(x),r);
                lemma_mul_inequality(f(x) as int,v as int,m as int);
                lemma_mul_is_commutative(m as int,f(x) as int);lemma_mul_is_commutative(m as int,v as int);}
            else {conditional(m,s.push(x),r);}
        }
        sum_risk(m,m,s,f,v,b);hit_bound(m,s);branch(m,s,q,f);
        let h=hits(m,s);let n=s.len();
        assert(m*b*v+h*m*v==(b+h)*(m*v)) by(nonlinear_arith);
        assert(b+n==q*n+pairs(q)) by(nonlinear_arith)
            requires b==r*(n+1)+pairs(r),q==r+1,pairs(q)==pairs(r)+r;
        lemma_mul_inequality((b+h) as int,(b+n) as int,(m*v) as int);
    }
}
pub proof fn birthday(m:nat,q:nat)
    ensures 2*m*wins(m,Seq::empty(),q)<=q*(q-1)*power(m,q),
{let s:Seq<nat>=Seq::empty();conditional(m,s,q);pairs_formula(q);
assert(2*m*wins(m,s,q)<=q*(q-1)*power(m,q)) by(nonlinear_arith)
    requires m*wins(m,s,q)<=pairs(q)*power(m,q), 2*pairs(q)==q*(q-1);}

/// The base-256 rank and its fixed-width inverse range over every possible nonce.
pub open spec fn rank(s:Seq<u8>)->nat
    decreases s.len(),
{if s.len()==0 {0} else {256*rank(s.drop_last())+s.last() as nat}}
pub open spec fn bytes(x:nat,n:nat)->Seq<u8>
    decreases n,
{if n==0 {Seq::empty()} else {bytes(x/256,(n-1) as nat).push((x%256) as u8)}}
pub proof fn byte_roundtrip(s:Seq<u8>)
    ensures rank(s)<power(256,s.len()),bytes(rank(s),s.len())==s,
    decreases s.len(),
{
    if s.len()>0 {
        let a=s.drop_last();let v=s.last() as nat;
        byte_roundtrip(a);
        assert(a.push(s.last()) =~= s);
        assert(power(256,s.len())==256*power(256,a.len()));
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(rank(s) as int,256,rank(a) as int,v as int);
    } else {assert(s =~= Seq::empty());}
}
pub proof fn rank_roundtrip(x:nat,n:nat)
    requires x<power(256,n),
    ensures bytes(x,n).len()==n,rank(bytes(x,n))==x,
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;
        assert(x/256<power(256,k));
        rank_roundtrip(x/256,k);
        let a=bytes(x/256,k);
        assert(bytes(x,n).drop_last() =~= a);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int,256);
    }
}
pub open spec fn space()->nat {power(256,32)}
pub proof fn challenge_space()
    ensures space()==115792089237316195423570985008687907853269984665640564039457584007913129639936nat,
{assert(power(256,32)==115792089237316195423570985008687907853269984665640564039457584007913129639936nat) by(compute);}
/// Raw nonce collisions observed even by an adaptive stopping rule imply a tie
/// on the pre-sampled tape. The two positions must identify distinct RNG calls.
pub proof fn observed(tape:Seq<nat>,i:int,j:int)
    requires 0<=i<tape.len(),0<=j<tape.len(),i!=j,tape[i]<space(),tape[j]<space(),
        bytes(tape[i],32)==bytes(tape[j],32),
    ensures repeats(tape),
{
    rank_roundtrip(tape[i],32);rank_roundtrip(tape[j],32);
    if i<j {assert(tape[i]==tape[j]);} else {assert(tape[j]==tape[i]);}
}
pub proof fn challenge_bound(q:nat)
    ensures 2*space()*wins(space(),Seq::empty(),q)<=q*(q-1)*power(space(),q),
{birthday(space(),q);}

/// With two two-valued draws the two equal tapes win and the two different tapes lose.
pub proof fn two_draws()
    ensures wins(2,Seq::empty(),2)==2,
{
    let e:Seq<nat>=Seq::empty();let a=e.push(0);let b=e.push(1);
    pushed(e,0);pushed(e,1);
    assert(a[0]==0 && b[0]==1);assert(hit(a,0));assert(!hit(a,1));assert(hit(b,1));assert(!hit(b,0));
    pushed(a,0);pushed(a,1);pushed(b,0);pushed(b,1);
    reveal_with_fuel(wins,6);reveal_with_fuel(row,6);
}
}
