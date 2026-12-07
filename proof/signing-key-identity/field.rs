use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;

verus! {

/// Unsigned big-endian fixed-width field representation.
pub type FieldBytes = [u8; 48];

pub open spec fn prime() -> int { 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319int }
pub open spec fn coefficient() -> int { 27580193559959705877849011840389048093056905856361568521428707301988689241309860865136260764883745107765439761230575int }

pub open spec fn be(bytes: Seq<u8>, n: nat) -> int
    recommends n <= bytes.len()
    decreases n
{
    if n == 0 { 0 } else { 256 * be(bytes, (n-1) as nat) + bytes[n-1] as int }
}

pub open spec fn radix(n: nat) -> int
    decreases n
{
    if n == 0 { 1 } else { 256 * radix((n-1) as nat) }
}

pub open spec fn value(a: FieldBytes) -> int { be(a@,48) }

pub proof fn bounds(a: Seq<u8>, n: nat)
    requires n <= a.len()
    ensures 0 <= be(a,n) < radix(n)
    decreases n
{
    if n > 0 { bounds(a,(n-1) as nat); }
}

pub proof fn same_prefix(a: Seq<u8>, b: Seq<u8>, n: nat)
    requires n <= a.len(), n <= b.len(),
             forall|i:int| 0 <= i < n ==> a[i] == b[i]
    ensures be(a,n) == be(b,n)
    decreases n
{
    if n > 0 { same_prefix(a,b,(n-1) as nat); }
}

pub proof fn unique_prefix(a: Seq<u8>, b: Seq<u8>, n: nat)
    requires n <= a.len(), n <= b.len(), be(a,n) == be(b,n)
    ensures forall|i:int| 0 <= i < n ==> a[i] == b[i]
    decreases n
{
    if n > 0 {
        let k = (n-1) as nat;
        assert(0 <= a[k as int] as int <= 255);
        assert(0 <= b[k as int] as int <= 255);
        assert(a[k as int] == b[k as int]);
        assert(be(a,k) == be(b,k));
        unique_prefix(a,b,k);
    }
}

pub fn prime_bytes() -> (p:FieldBytes)
    ensures value(p) == prime()
{
    let p:FieldBytes = [
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0xff,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff,
    ];
    assert(value(p) == prime()) by(compute);
    p
}

fn coefficient_bytes() -> (b:FieldBytes)
    ensures value(b) == coefficient()
{
    let b:FieldBytes = [
        0xb3, 0x31, 0x2f, 0xa7, 0xe2, 0x3e, 0xe7, 0xe4, 0x98, 0x8e, 0x05, 0x6b,
        0xe3, 0xf8, 0x2d, 0x19, 0x18, 0x1d, 0x9c, 0x6e, 0xfe, 0x81, 0x41, 0x12,
        0x03, 0x14, 0x08, 0x8f, 0x50, 0x13, 0x87, 0x5a, 0xc6, 0x56, 0x39, 0x8d,
        0x8a, 0x2e, 0xd1, 0x9d, 0x2a, 0x85, 0xc8, 0xed, 0xd3, 0xec, 0x2a, 0xef,
    ];
    assert(value(b) == coefficient()) by(compute);
    b
}

// Propagate either carries or borrows from low to high, then install the
// remembered low digit. The integer equation describes the complete prefix.
fn digits(a:&FieldBytes, b:&FieldBytes, out:&mut FieldBytes,
          n:usize, incoming:u16, subtract:bool) -> (carry:u16)
    requires n <= 48, incoming <= 1
    ensures carry <= 1,
        if subtract {
            be(final(out)@,n as nat) - (carry as int)*radix(n as nat) ==
                be(a@,n as nat) - be(b@,n as nat) - incoming
        } else {
            be(final(out)@,n as nat) + (carry as int)*radix(n as nat) ==
                be(a@,n as nat) + be(b@,n as nat) + incoming
        }
    decreases n
{
    if n == 0 { return incoming; }
    let k = n-1;
    let x = a[k] as u16;
    let y = b[k] as u16;
    let wide = if subtract { 256+x-y-incoming } else { x+y+incoming };
    let bit = if subtract { if wide < 256 { 1u16 } else { 0 } }
              else { wide/256 };
    let low = (wide % 256) as u8;
    let c = digits(a,b,out,k,bit,subtract);
    let ghost before = *out;
    out[k] = low;
    proof {
        same_prefix(before@,out@,k as nat);
        assert(radix(n as nat) == 256*radix(k as nat));
        assert((c as int)*radix(n as nat) == 256*((c as int)*radix(k as nat))) by(nonlinear_arith)
            requires radix(n as nat)==256*radix(k as nat);
    }
    c
}

pub fn less(a:&FieldBytes,b:&FieldBytes) -> (r:bool)
    ensures r == (value(*a) < value(*b))
{
    let mut scratch = [0u8;48];
    let borrow = digits(a,b,&mut scratch,48,0,true);
    proof { bounds(scratch@,48); }
    borrow != 0
}

pub open spec fn canonical(a:FieldBytes) -> bool { 0 <= value(a) < prime() }

// Addition may overflow the 48-byte buffer. A carry or a successful
// subtraction of p selects the reduced low words, since the sum is below 2p.
fn add(a:&FieldBytes,b:&FieldBytes,p:&FieldBytes) -> (r:FieldBytes)
    requires canonical(*a), canonical(*b), value(*p) == prime()
    ensures canonical(r), value(r) == (value(*a)+value(*b))%prime()
{
    let mut low=[0u8;48];
    let carry = digits(a,b,&mut low,48,0,false);
    let mut minus=[0u8;48];
    let borrow = digits(&low,p,&mut minus,48,0,true);
    let take = carry != 0 || borrow == 0;
    proof {
        bounds(low@,48);
        bounds(minus@,48);
        bounds(p@,48);
        let sum = value(*a)+value(*b);
        if carry == 1 { assert(borrow == 1); }
        if take {
            assert(value(minus) == sum-prime());
            assert(0 <= value(minus) < prime());
            lemma_mod_multiples_vanish(1,value(minus),prime());
        } else { assert(0 <= sum < prime()); }
    }
    if take { minus } else { low }
}

pub open spec fn two(k:nat) -> int
    decreases k
{
    if k == 0 {1} else {2*two((k-1) as nat)}
}

proof fn add_mod_left(a:int,b:int,m:int)
    requires m>0
    ensures (a%m+b)%m == (a+b)%m
{
    lemma_mod_twice(a,m);
    lemma_add_mod_noop(a,b,m);
    lemma_add_mod_noop(a%m,b,m);
}

proof fn sub_mod_left(a:int,b:int,m:int)
    requires m>0
    ensures (a%m-b)%m == (a-b)%m
{
    lemma_mod_twice(a,m);
    lemma_sub_mod_noop(a,b,m);
    lemma_sub_mod_noop(a%m,b,m);
}

proof fn double_then_add(left:int, x:int, previous:int, bit:int)
    requires prime()>0, left == previous % prime(), 0 <= bit <= 1
    ensures ((left+left)%prime() + bit*x)%prime() == (2*previous + bit*x)%prime()
{
    lemma_add_mod_noop(previous,previous,prime());
    add_mod_left(2*previous,bit*x,prime());
}

// Evaluate (2^bits)*acc + d*x by successive doubling. Leading zero
// bits still double the already-consumed big-endian prefix.
fn fold_digit(acc:&FieldBytes,x:&FieldBytes,p:&FieldBytes,d:u8,bits:u8) -> (out:FieldBytes)
    requires canonical(*acc),canonical(*x),value(*p)==prime(),(d as int)<two(bits as nat),bits<=8
    ensures canonical(out),value(out)==(two(bits as nat)*value(*acc)+(d as int)*value(*x))%prime()
    decreases bits
{
    if bits==0 {return *acc;}
    let half = d/2;
    let ghost weight = two((bits-1) as nat);
    let partial = fold_digit(acc,x,p,half,bits-1);
    let doubled = add(&partial,&partial,p);
    let bit = d%2;
    proof {
        let z=weight*value(*acc)+(half as int)*value(*x);
        double_then_add(value(partial),value(*x),z,bit as int);
        assert((2*weight)*value(*acc) == 2*(weight*value(*acc))) by(nonlinear_arith);
        assert((d as int)*value(*x) == 2*((half as int)*value(*x)) + (bit as int)*value(*x))
            by(nonlinear_arith) requires d as int == 2*(half as int)+bit as int;
        if bit == 0 { lemma_mod_twice(2*z,prime()); }
    }
    if bit==1 {add(&doubled,x,p)} else {doubled}
}

fn mul(a:&FieldBytes,b:&FieldBytes,p:&FieldBytes) -> (out:FieldBytes)
    requires canonical(*a),canonical(*b),value(*p)==prime()
    ensures canonical(out),value(out)==(value(*a)*value(*b))%prime()
{
    let mut acc=[0u8;48];
    proof { assert(value(acc)==0) by(compute); }
    let mut i:usize=0;
    while i<48
        invariant i<=48, canonical(*a), canonical(*b), value(*p)==prime(), canonical(acc), value(acc)==(value(*a)*be(b@,i as nat))%prime()
        decreases 48-i
    {
        let digit = b[i];
        proof {assert(two(8)==256) by(compute);}
        acc=fold_digit(&acc,a,p,digit,8);
        proof {
            let x=value(*a);
            let prefix=be(b@,i as nat);
            let wide=x*prefix;
            lemma_mul_mod_noop_right(256,wide,prime());
            add_mod_left(256*(wide%prime()),(digit as int)*x,prime());
            add_mod_left(256*wide,(digit as int)*x,prime());
            assert(x*(256*prefix+(digit as int))==256*(x*prefix)+(digit as int)*x) by(nonlinear_arith);
            assert(be(b@,(i+1) as nat)==256*prefix+digit);
        }
        i+=1;
    }
    acc
}

pub open spec fn pair(x:int,y:int) -> bool {
    0<=x<prime() && 0<=y<prime() && (y*y)%prime()==(x*x*x-3*x+coefficient())%prime()
}

/// Compare (Y^2 + 3X) mod p to (X^3 + b) mod p on canonical inputs.
pub fn on_curve(x:&FieldBytes,y:&FieldBytes,p:&FieldBytes) -> (ok:bool)
    requires canonical(*x),canonical(*y),value(*p)==prime()
    ensures ok == pair(value(*x),value(*y))
{
    let b=coefficient_bytes();
    let xx=mul(x,x,p);
    let xxx=mul(&xx,x,p);
    let yy=mul(y,y,p);
    let twice=add(x,x,p);
    let triple=add(&twice,x,p);
    let left=add(&yy,&triple,p);
    let right=add(&xxx,&b,p);
    let answer= !less(&left,&right) && !less(&right,&left);
    proof {
        let u=value(*x);
        let v=value(*y);
        let f=prime();
        let c=coefficient();
        lemma_mul_mod_noop_left(u*u,u,f);
        add_mod_left(u+u,u,f);
        lemma_add_mod_noop(v*v,3*u,f);
        add_mod_left(u*u*u,c,f);
        sub_mod_left(v*v+3*u,3*u,f);
        sub_mod_left(u*u*u+c,3*u,f);
        add_mod_left(v*v,3*u,f);
        add_mod_left(u*u*u-3*u+c,3*u,f);
    }
    answer
}
}
