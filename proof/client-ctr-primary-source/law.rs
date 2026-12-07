use vstd::prelude::*;

verus! {

// Zero and interrupted replies share a retry class. Other errno values exit this mode.
pub enum Reply { Bytes(Seq<u8>), Retry, OtherError }
pub enum Status { Direct, Filled, Fallback }
pub struct State { pub saved: Seq<u8>, pub attempts_left: int, pub status: Status }

pub open spec fn valid(s: State) -> bool {
    0 <= s.saved.len() <= 48 && match s.status {
        Status::Direct => s.saved.len() < 48 && 1 <= s.attempts_left <= 3,
        Status::Filled => s.saved.len() == 48,
        Status::Fallback => s.saved.len() < 48,
    }
}

pub open spec fn initial() -> State {
    State {saved: Seq::empty(), attempts_left: 3, status: Status::Direct}
}

pub open spec fn permitted(s: State, r: Reply) -> bool {
    s.status == Status::Direct && match r {
        Reply::Bytes(bytes) => 0 < bytes.len() && bytes.len() + s.saved.len() <= 48,
        _ => true,
    }
}

pub open spec fn after(s: State, r: Reply) -> State {
    match r {
        Reply::Bytes(bytes) => State {saved: s.saved + bytes, attempts_left: 3,
            status: if s.saved.len() + bytes.len() == 48 {Status::Filled} else {Status::Direct}},
        Reply::Retry => State {saved: s.saved, attempts_left: s.attempts_left - 1,
            status: if s.attempts_left == 1 {Status::Fallback} else {Status::Direct}},
        Reply::OtherError => State {saved: s.saved, attempts_left: 0, status: Status::Fallback},
    }
}

pub open spec fn potential(s: State) -> int {
    if s.status == Status::Direct {3 * (48 - s.saved.len()) + s.attempts_left - 3} else {0}
}

pub proof fn advance(s: State, r: Reply)
    requires valid(s), permitted(s, r),
    ensures valid(after(s,r)), 0 <= potential(after(s,r)) < potential(s),
{ }

pub open spec fn finished(s: State, steps: Seq<Reply>) -> State
    decreases steps.len(),
{
    if steps.len()==0 {s} else {after(finished(s,steps.drop_last()),steps.last())}
}

pub open spec fn legal(s: State, steps: Seq<Reply>) -> bool
    decreases steps.len(),
{
    steps.len()==0 || legal(s,steps.drop_last())
        && permitted(finished(s,steps.drop_last()),steps.last())
}

pub open spec fn bytes(steps: Seq<Reply>) -> Seq<u8>
    decreases steps.len(),
{
    if steps.len()==0 {Seq::empty()} else {
        let prev = bytes(steps.drop_last());
        match steps.last() {Reply::Bytes(data) => prev + data, _ => prev}
    }
}

// This statement also applies to histories stopped before the next Linux reply.
pub proof fn prefix(s: State, steps: Seq<Reply>)
    requires valid(s), legal(s,steps),
    ensures valid(finished(s,steps)), 0 <= potential(finished(s,steps)),
        steps.len() + potential(finished(s,steps)) <= potential(s),
        finished(s,steps).saved == s.saved + bytes(steps),
    decreases steps.len(),
{
    if steps.len() > 0 {
        let prev = steps.drop_last();
        prefix(s,prev);
        advance(finished(s,prev),steps.last());
        assert(finished(s,steps).saved =~= s.saved + bytes(steps));
    } else {assert(s.saved =~= s.saved + bytes(steps));}
}

pub proof fn direct_bound(steps: Seq<Reply>)
    requires legal(initial(),steps),
    ensures steps.len() <= 144, finished(initial(),steps).saved == bytes(steps),
        finished(initial(),steps).status == Status::Filled ==> bytes(steps).len()==48,
{
    prefix(initial(),steps);
    assert(initial().saved + bytes(steps) =~= bytes(steps));
}

pub open spec fn addr_byte(addr: u64, i: int) -> u8 {
    if 0 <= i < 8 {(addr >> (8*i) as u32) as u8} else {0}
}
pub open spec fn mix(word: Seq<u8>, addr: u64) -> Seq<u8> {
    Seq::new(word.len(),|i:int| word[i] ^ addr_byte(addr,i))
}
pub proof fn invert(word: Seq<u8>, addr: u64)
    ensures mix(mix(word,addr),addr) == word,
{
    assert forall|i:int| 0 <= i < word.len() implies mix(mix(word,addr),addr)[i] == word[i] by {
        let b = word[i]; let mask = addr_byte(addr,i);
        assert((b ^ mask) ^ mask == b) by(bit_vector);
    }
    assert(mix(mix(word,addr),addr) =~= word);
}

pub struct Ticket { pub raw:Seq<u8>, pub addr:u64, pub returned:bool, pub weight:nat }
pub open spec fn mass(xs:Seq<Ticket>, addr:u64, value:Seq<u8>, mixed:bool) -> nat
    decreases xs.len(),
{
    if xs.len()==0 {0} else {
        let t=xs.last();
        let word=if mixed {mix(t.raw,t.addr)} else {t.raw};
        mass(xs.drop_last(),addr,value,mixed) + if t.returned && t.addr==addr
            && t.raw.len()==48 && word==value {t.weight} else {0}
    }
}

// Conditional on one actual address, every mixed point has exactly the corresponding raw mass.
pub proof fn fixed_address_mass(xs:Seq<Ticket>, addr:u64, value:Seq<u8>)
    requires value.len()==48,
    ensures mass(xs,addr,value,true)==mass(xs,addr,mix(value,addr),false),
    decreases xs.len(),
{
    if xs.len()>0 {
        fixed_address_mass(xs.drop_last(),addr,value);
        let t=xs.last();
        invert(t.raw,addr);invert(value,addr);
    }
}

}
