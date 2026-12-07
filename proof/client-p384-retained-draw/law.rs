// Exact finite masses, with one outcome for each complete original 48-byte draw.
use vstd::prelude::*;
use crate::history::{self, Draw, Outcome};
verus! {

pub open spec fn alphabet() -> nat {
    0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000nat
}
pub open spec fn over_count() -> nat { (alphabet()-history::prime()) as nat }

pub open spec fn encode(n:nat, x:nat) -> Seq<u8> decreases n {
    if n==0 { Seq::empty() }
    else { encode((n-1) as nat,x/256).push((x%256) as u8) }
}
pub proof fn encode_value(n:nat,x:nat)
    requires x<history::radix(n),
    ensures encode(n,x).len()==n, history::big_endian(encode(n,x))==x,
    decreases n
{
    if n>0 {
        encode_value((n-1) as nat,x/256);
        let b=encode(n,x);
        assert(b.drop_last() =~= encode((n-1) as nat,x/256));
    }
}
pub proof fn alphabet_bytes()
    ensures history::radix(48)==alphabet(), 1<history::prime()<alphabet()
{
    assert(history::radix(48)==alphabet()) by(compute);
}
pub proof fn all_original_octets(b:Seq<u8>)
    requires b.len()==48,
    ensures history::big_endian(b)<alphabet(), encode(48, history::big_endian(b))==b
{
    alphabet_bytes();
    history::magnitude_bound(b);
    encode_value(48,history::big_endian(b));
    history::same_value_same_encoding(b,encode(48,history::big_endian(b)));
}

// The supplied score disregards the ordinal, while replay and the native
// transition still identify the byte string at the exact accepted ordinal.
pub enum Score { Retained(nat,nat), Waiting, Exhausted }
pub open spec fn hit(t:Score,o:Outcome) -> nat {
    match t {
        Score::Retained(lo,hi) => if o is Scale && lo<=o->Scale_1<hi {1} else {0},
        Score::Waiting => if o is Waiting {1} else {0},
        Score::Exhausted => if o is Unscaled {1} else {0},
    }
}
pub open spec fn allowed(t:Score) -> bool {
    match t {Score::Retained(lo,hi) => 1<=lo<=hi<=history::prime(), _=>true}
}
pub open spec fn next(k:nat,i:int,x:nat) -> Outcome {
    history::advance(Outcome::Waiting(k),Draw::Imported(encode(48,x)),i)
}
pub proof fn classified(k:nat,i:int,x:nat)
    requires k<=99, x<alphabet(),
    ensures next(k,i,x)==
       if k==99 { Outcome::Unscaled(i) }
       else if x>=history::prime() { Outcome::Waiting(k+1) }
       else if x==0 { Outcome::Waiting(0) }
       else { Outcome::Scale(i,x) }
{
    alphabet_bytes(); encode_value(48,x);
}
pub proof fn real_prefix(h:Seq<Draw>,k:nat,b:Seq<u8>)
    requires history::valid(h), history::replay(h)==Outcome::Waiting(k), b.len()==48,
    ensures k<=99, history::replay(h.push(Draw::Imported(b)))==
                   next(k,h.len() as int,history::big_endian(b))
{
    history::exact_first_return(h);
    all_original_octets(b);
    assert(h.push(Draw::Imported(b)).drop_last() =~= h);
}

pub open spec fn power(b:nat,n:nat) -> nat decreases n {
    if n==0 {1} else {b*power(b,(n-1) as nat)}
}
// Sum the original transition over every possible next word; unused suffix
// words on a terminal path have total multiplicity D^n. Thus the denominator
// is the same for all paths regardless of when the verifier returns.
pub open spec fn mass(n:nat,k:nat,t:Score) -> nat decreases n,0nat,0nat {
    if n==0 {hit(t,Outcome::Waiting(k))}
    else { upto((n-1) as nat,k,t,alphabet()) }
}
pub open spec fn branch(n:nat,k:nat,t:Score,x:nat) -> nat decreases n,1nat,0nat {
    match next(k,0,x) {
        Outcome::Waiting(j) => mass(n,j,t),
        o => power(alphabet(),n)*hit(t,o),
    }
}
pub open spec fn upto(n:nat,k:nat,t:Score,b:nat) -> nat decreases n,2nat,b {
    if b==0 {0} else {upto(n,k,t,(b-1) as nat)+branch(n,k,t,(b-1) as nat)}
}
#[verifier::nonlinear]
proof fn constant_span(n:nat,k:nat,t:Score,a:nat,b:nat,c:nat)
    requires a<=b, forall|x:nat| a<=x<b ==> #[trigger] branch(n,k,t,x)==c,
    ensures upto(n,k,t,b)==upto(n,k,t,a)+(b-a)*c,
    decreases b
{
    if b>a {
        constant_span(n,k,t,a,(b-1) as nat,c);
        assert(branch(n,k,t,(b-1) as nat)==c);
    }
}
pub open spec fn interval(t:Score) -> (nat,nat) {
    match t {Score::Retained(lo,hi)=>(lo,hi),_=>(1,1)}
}
#[verifier::nonlinear]
pub proof fn recurrence(n:nat,k:nat,t:Score)
    requires k<=99, allowed(t),
    ensures mass(n+1,k,t)==
        if k==99 {power(alphabet(),n+1)*hit(t,Outcome::Unscaled(0))}
        else {
            let (lo,hi)=interval(t);
            mass(n,0,t) + ((hi-lo) as nat)*power(alphabet(),n)
                + over_count()*mass(n,k+1,t)
        }
{
    let d=alphabet();let p=history::prime();let (lo,hi)=interval(t);
    if k==99 {
        let c=power(d,n)*hit(t,Outcome::Unscaled(0));
        assert forall|x:nat| x<d implies #[trigger] branch(n,k,t,x)==c by {classified(k,0,x);}
        constant_span(n,k,t,0,d,c);
        assert(d*c==power(d,n+1)*hit(t,Outcome::Unscaled(0)));
    } else {
        assert forall|x:nat| x<1 implies #[trigger] branch(n,k,t,x)==mass(n,0,t) by {classified(k,0,x);}
        assert forall|x:nat| 1<=x<lo implies #[trigger] branch(n,k,t,x)==0 by {classified(k,0,x);}
        assert forall|x:nat| lo<=x<hi implies #[trigger] branch(n,k,t,x)==power(d,n) by {classified(k,0,x);}
        assert forall|x:nat| hi<=x<p implies #[trigger] branch(n,k,t,x)==0 by {classified(k,0,x);}
        assert forall|x:nat| p<=x<d implies #[trigger] branch(n,k,t,x)==mass(n,k+1,t) by {classified(k,0,x);}
        constant_span(n,k,t,0,1,mass(n,0,t));
        constant_span(n,k,t,1,lo,0);
        constant_span(n,k,t,lo,hi,power(d,n));
        constant_span(n,k,t,hi,p,0);
        constant_span(n,k,t,p,d,mass(n,k+1,t));
    }
}

// Exactly uniform among the retained values at *each finite horizon*.
#[verifier::nonlinear]
pub proof fn retained_interval(n:nat,k:nat,lo:nat,hi:nat)
    requires k<=99, 1<=lo<=hi<=history::prime(),
    ensures mass(n,k,Score::Retained(lo,hi))==(hi-lo)*mass(n,k,Score::Retained(1,2)),
    decreases n
{
    if n>0 {
        let m=(n-1) as nat;
        let target=Score::Retained(lo,hi);let single=Score::Retained(1,2);
        recurrence(m,k,target);recurrence(m,k,single);
        if k<99 {
            retained_interval(m,0,lo,hi);retained_interval(m,k+1,lo,hi);
            assert(mass(n,k,target)==(hi-lo)*mass(n,k,single));
        }
    }
}
#[verifier::nonlinear]
pub proof fn waiting_tail(n:nat,k:nat)
    requires k<=99,
    ensures mass(n,k,Score::Waiting)<=power(over_count()+1,n),
    decreases n
{
    if n>0 {
        let m=(n-1) as nat;let w=Score::Waiting;
        recurrence(m,k,w);
        if k<99 {
            waiting_tail(m,0);waiting_tail(m,k+1);
            assert(mass(n,k,w)<=power(over_count()+1,n));
        }
    }
}
// Exact earliest exhaustion. The last imported word is unexamined; all D
// choices for it contribute after exactly 99 preceding over-range words.
#[verifier::nonlinear]
pub proof fn first_exhaustion(n:nat,k:nat)
    requires k<=99, n+k<=100,
    ensures mass(n,k,Score::Exhausted)==if n+k<100 {0}
        else {alphabet()*power(over_count(),(99-k) as nat)},
    decreases n
{
    if n>0 {
        let m=(n-1) as nat;let e=Score::Exhausted;
        recurrence(m,k,e);
        if k<99 {
            first_exhaustion(m,0);first_exhaustion(m,k+1);
            if n+k==100 {
                assert(mass(n,k,e)==alphabet()*power(over_count(),(99-k) as nat));
            }
        }
    }
}

// A finite-horizon upper bound for every eventual exhaustion prefix,
 // including paths that restart this native range arbitrarily often on zero.
pub open spec fn potential(k:nat) -> nat {
    power(over_count()+1,(99-k) as nat)*power(alphabet(),k)
}
#[verifier::nonlinear]
proof fn potential_step(k:nat)
    requires k<99,
    ensures alphabet()*potential(k)==(over_count()+1)*potential(k+1),
            potential(k)<=potential(k+1)
{
    assert(power(over_count()+1,(99-k) as nat)==
        (over_count()+1)*power(over_count()+1,(98-k) as nat));
    assert(power(alphabet(),k+1)==alphabet()*power(alphabet(),k));
}
#[verifier::nonlinear]
proof fn potential_lower(k:nat)
    requires k<=99, ensures potential(0)<=potential(k), decreases k
{
    if k>0 {potential_lower((k-1) as nat);potential_step((k-1) as nat);}
}
#[verifier::nonlinear]
pub proof fn exhaustion_bound(n:nat,k:nat)
    requires k<=99,
    ensures mass(n,k,Score::Exhausted)*power(alphabet(),99)<=power(alphabet(),n)*potential(k),
    decreases n
{
    let d=alphabet();let h=over_count()+1;let e=Score::Exhausted;
    if n>0 {
        let m=(n-1) as nat;
        recurrence(m,k,e);
        if k<99 {
            exhaustion_bound(m,0);exhaustion_bound(m,k+1);
            potential_step(k);potential_lower(k+1);
            assert(potential(0)+over_count()*potential(k+1)<=d*potential(k));
            assert(mass(n,k,e)==mass(m,0,e)+over_count()*mass(m,k+1,e));
        }
    }
}
#[verifier::nonlinear]
pub proof fn partition(n:nat,k:nat)
    requires k<=99,
    ensures mass(n,k,Score::Waiting)+mass(n,k,Score::Exhausted)
              +mass(n,k,Score::Retained(1,history::prime()))==power(alphabet(),n),
    decreases n
{
    if n>0 {
        let m=(n-1) as nat;
        recurrence(m,k,Score::Waiting);recurrence(m,k,Score::Exhausted);
        recurrence(m,k,Score::Retained(1,history::prime()));
        if k<99 {partition(m,0);partition(m,k+1);}
    }
}
} // verus!
