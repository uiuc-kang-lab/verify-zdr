//! Canonical collector line and bounded streaming prefix decoder.
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_bound};
use vstd::prelude::*;

verus! {

pub const MAX_FRAME: usize = 50;
pub const HEADER: [u8; 11] = [b'{', b'"', b'a', b'd', b'd', b'r', b'e', b's', b's', b'"', b':'];
pub const ACCEPT: [u8; 18] = [
    b',', b'"', b'a', b'c', b'c', b'e', b'p', b't', b'e', b'd', b'"', b':',
    b't', b'r', b'u', b'e', b'}', b'\n',
];
pub const REFUSE: [u8; 19] = [
    b',', b'"', b'a', b'c', b'c', b'e', b'p', b't', b'e', b'd', b'"', b':',
    b'f', b'a', b'l', b's', b'e', b'}', b'\n',
];

pub open spec fn digit(n: nat) -> u8 { (48+n) as u8 }

pub open spec fn decimal(n: nat) -> Seq<u8>
    decreases n,
{
    if n < 10 { seq![digit(n)] } else { decimal(n/10).push(digit(n%10)) }
}

pub open spec fn numeral(bytes: Seq<u8>) -> nat
    decreases bytes.len(),
{
    if bytes.len() == 0 {
        0
    } else {
        10*numeral(bytes.drop_last()) + ((bytes.last() as int)-48) as nat
    }
}

pub open spec fn pow10(k: nat) -> nat
    decreases k,
{
    if k == 0 { 1 } else { 10*pow10((k-1) as nat) }
}

pub proof fn canonical_digits(n: nat)
    ensures
        decimal(n).len() > 0,
        forall|i: int| 0 <= i < decimal(n).len() ==> 48 <= #[trigger] decimal(n)[i] <= 57,
        n > 0 ==> decimal(n)[0] != 48u8,
        decimal(n).len() > 1 ==> decimal(n)[0] != 48u8,
        numeral(decimal(n)) == n,
    decreases n,
{
    let bytes = decimal(n);
    reveal_with_fuel(numeral,2);
    if n < 10 {
        assert(bytes.drop_last() =~= Seq::<u8>::empty());
        assert(bytes[0] == digit(n) && bytes.last() == digit(n));
        assert forall|i: int| 0 <= i < bytes.len() implies 48 <= #[trigger] bytes[i] <= 57 by {
            assert(i == 0);
        }
        assert((bytes.last() as int)-48 == n);
        assert(numeral(bytes) == n);
    } else {
        let q = n/10;
        let r = n%10;
        lemma_fundamental_div_mod(n as int,10);
        lemma_mod_bound(n as int,10);
        canonical_digits(q);
        let before = decimal(q);
        assert(bytes =~= before.push(digit(r)));
        assert(bytes.drop_last() =~= before);
        assert(bytes.last() == digit(r));
        assert((bytes.last() as int)-48 == r);
        assert(n == 10*q+r);
        assert(numeral(bytes) == 10*numeral(before)+r);
        assert forall|i: int| 0 <= i < bytes.len() implies 48 <= #[trigger] bytes[i] <= 57 by {
            if i < before.len() { assert(bytes[i] == before[i]); }
            else { assert(i == before.len() && bytes[i] == digit(r)); }
        }
    }
}

proof fn decimal_width(n: nat, digits: nat)
    requires digits > 0, n < pow10(digits),
    ensures decimal(n).len() <= digits,
    decreases digits,
{
    if n >= 10 {
        let less = (digits-1) as nat;
        let p = pow10(less);
        assert(pow10(digits) == 10*p);
        if less == 0 { assert(p == 1); }
        lemma_fundamental_div_mod(n as int,10);
        lemma_mod_bound(n as int,10);
        assert(n/10 < p);
        decimal_width(n/10,less);
    }
}

pub proof fn full_u64(n: u64)
    ensures 1 <= decimal(n as nat).len() <= 20,
        numeral(decimal(n as nat)) == n as nat,
{
    assert(pow10(20) == 100000000000000000000nat) by (compute);
    assert(n as nat <= 18446744073709551615nat);
    decimal_width(n as nat,20);
    canonical_digits(n as nat);
}

pub open spec fn header() -> Seq<u8> { HEADER@ }

pub open spec fn trailer(accepted: bool) -> Seq<u8> {
    if accepted { ACCEPT@ } else { REFUSE@ }
}

pub open spec fn line(address: nat, accepted: bool) -> Seq<u8> {
    header()+decimal(address)+trailer(accepted)
}

fn append_decimal(out: &mut Vec<u8>, n: u64)
    ensures final(out)@ == old(out)@+decimal(n as nat),
    decreases n,
{
    if n >= 10 {
        append_decimal(out,n/10);
    }
    let r = (n%10) as u8;
    assert(r <= 9);
    out.push(48u8+r);
    if n >= 10 {
        let ghost before = decimal((n/10) as nat);
        assert(final(out)@ =~= old(out)@+before.push(digit((n%10) as nat)));
    } else {
        assert(final(out)@ =~= old(out)@+seq![digit(n as nat)]);
    }
}

pub fn render(address: u64, accepted: bool) -> (out: Vec<u8>)
    ensures out@ == line(address as nat,accepted), out@.len() <= MAX_FRAME,
{
    let mut out = Vec::new();
    out.extend_from_slice(&HEADER);
    append_decimal(&mut out,address);
    if accepted {
        out.extend_from_slice(&ACCEPT);
    } else {
        out.extend_from_slice(&REFUSE);
    }
    proof { full_u64(address); }
    out
}

pub open spec fn prefix(pattern: Seq<u8>, seen: Seq<u8>) -> bool {
    &&& seen.len() <= pattern.len()
    &&& forall|i: int| 0 <= i < seen.len() ==> #[trigger] seen[i] == pattern[i]
}

proof fn prefix_push(pattern: Seq<u8>, prior: Seq<u8>, byte: u8)
    ensures prefix(pattern,prior.push(byte)) <==>
        prefix(pattern,prior) && prior.len() < pattern.len() && pattern[prior.len() as int] == byte,
{
    let next = prior.push(byte);
    if prefix(pattern,next) {
        assert(next[prior.len() as int] == byte);
        assert forall|i: int| 0 <= i < prior.len() implies #[trigger] prior[i] == pattern[i] by {
            assert(next[i] == prior[i]);
        }
    } else if prefix(pattern,prior) && prior.len() < pattern.len() && pattern[prior.len() as int] == byte {
        assert forall|i: int| 0 <= i < next.len() implies #[trigger] next[i] == pattern[i] by {
            if i < prior.len() { assert(next[i] == prior[i]); }
            else { assert(i == prior.len() && next[i] == byte); }
        }
    }
}

#[derive(Clone, Copy)]
pub enum Status {
    Pending,
    Complete(bool),
    Stopped,
}

pub open spec fn classify(address: u64, seen: Seq<u8>) -> Status {
    if seen == line(address as nat,true) {
        Status::Complete(true)
    } else if seen == line(address as nat,false) {
        Status::Complete(false)
    } else if prefix(line(address as nat,true),seen) || prefix(line(address as nat,false),seen) {
        Status::Pending
    } else {
        Status::Stopped
    }
}

pub proof fn complete_uses_canonical_u64(address: u64, seen: Seq<u8>, bit: bool)
    requires classify(address,seen) == Status::Complete(bit),
    ensures ({
        let digits = seen.subrange(header().len() as int, seen.len() - trailer(bit).len());
        &&& digits == decimal(address as nat)
        &&& 1 <= digits.len() <= 20
        &&& numeral(digits) == address as nat <= 18446744073709551615nat
        &&& digits.len() > 1 ==> digits[0] != 48u8
        &&& forall|i: int| 0 <= i < digits.len() ==> 48 <= #[trigger] digits[i] <= 57
    }),
{
    let first = header().len() as int;
    let last = seen.len() - trailer(bit).len();
    let bytes = decimal(address as nat);
    assert(seen == line(address as nat,bit));
    assert(seen.subrange(first,last) =~= bytes);
    full_u64(address);
    canonical_digits(address as nat);
}

pub struct Decoder {
    address: u64,
    accepted: Vec<u8>,
    refused: Vec<u8>,
    offset: usize,
    may_accept: bool,
    may_refuse: bool,
    seen: Ghost<Seq<u8>>,
}

impl Decoder {
    pub closed spec fn address(&self) -> u64 { self.address }
    pub closed spec fn input(&self) -> Seq<u8> { self.seen@ }
    pub closed spec fn valid(&self) -> bool {
        &&& self.accepted@ == line(self.address as nat,true)
        &&& self.refused@ == line(self.address as nat,false)
        &&& self.accepted.len() <= MAX_FRAME
        &&& self.refused.len() <= MAX_FRAME
        &&& self.offset <= MAX_FRAME
        &&& self.may_accept == prefix(self.accepted@,self.input())
        &&& self.may_refuse == prefix(self.refused@,self.input())
        &&& (self.may_accept || self.may_refuse) ==> self.offset == self.input().len()
    }

    pub fn start(address: u64) -> (d: Self)
        ensures d.valid(), d.address() == address, d.input().len() == 0,
    {
        let accepted = render(address,true);
        let refused = render(address,false);
        Decoder { address, accepted, refused, offset: 0, may_accept: true, may_refuse: true,
            seen: Ghost(Seq::empty()) }
    }

    pub fn status(&self) -> (s: Status)
        requires self.valid(),
        ensures s == classify(self.address(),self.input()),
    {
        if self.may_accept && self.offset == self.accepted.len() {
            assert(self.accepted@ =~= self.input());
            Status::Complete(true)
        } else if self.may_refuse && self.offset == self.refused.len() {
            assert(self.refused@ =~= self.input());
            Status::Complete(false)
        } else if self.may_accept || self.may_refuse {
            Status::Pending
        } else {
            Status::Stopped
        }
    }

    pub fn has_partial(&self) -> (partial: bool)
        requires self.valid(),
        ensures partial == (classify(self.address(),self.input()) is Pending && self.input().len() > 0),
    {
        self.offset != 0 && matches!(self.status(),Status::Pending)
    }

    fn push(&mut self, byte: u8)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).address() == old(self).address(),
            final(self).input() == old(self).input().push(byte),
    {
        let ghost p = self.input();
        proof {
            prefix_push(self.accepted@,p,byte);
            prefix_push(self.refused@,p,byte);
        }
        self.may_accept = self.may_accept && self.offset < self.accepted.len()
            && self.accepted[self.offset] == byte;
        self.may_refuse = self.may_refuse && self.offset < self.refused.len()
            && self.refused[self.offset] == byte;
        if self.may_accept || self.may_refuse {
            assert(self.offset < MAX_FRAME);
            self.offset += 1;
        }
        self.seen = Ghost(p.push(byte));
    }

    pub fn feed(&mut self, bytes: &[u8]) -> (result: Status)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).address() == old(self).address(),
            final(self).input() == old(self).input()+bytes@,
            result == classify(final(self).address(),final(self).input()),
    {
        let ghost p = self.input();
        let ghost address = self.address();
        if bytes.len() > MAX_FRAME {
            self.may_accept = false;
            self.may_refuse = false;
            self.seen = Ghost(p+bytes@);
            return Status::Stopped;
        }
        let mut i = 0usize;
        while i < bytes.len()
            invariant
                0 <= i <= bytes.len(),
                self.valid(), self.address() == address,
                self.input() == p+bytes@.take(i as int),
            decreases bytes.len()-i,
        {
            self.push(bytes[i]);
            assert(bytes@.take(i as int+1) =~= bytes@.take(i as int).push(bytes@[i as int]));
            assert((p+bytes@.take(i as int)).push(bytes@[i as int]) =~= p+bytes@.take(i as int+1));
            i += 1;
        }
        assert(bytes@.take(bytes.len() as int) =~= bytes@);
        self.status()
    }
}

} // verus!
