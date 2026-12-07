pub mod last_byte {
use super::*;
use stopped_public_observer::{cut, Cut, Item, Rule};

verus! {
// The executable columns are the monitored suffix and a single terminal report.
pub struct Row { pub word: Vec<u64>, pub terminal: Vec<u64> }
pub struct Arm { pub common: Vec<u64>, pub rows: Vec<Row> }

pub open spec fn equal_row(a: Row, b: Row) -> bool {
    a.word@ == b.word@ && a.terminal@ == b.terminal@
}
pub open spec fn matched(a: &Arm, b: &Arm) -> bool {
    &&& a.common@ == b.common@
    &&& a.rows.len() == 257 && b.rows.len() == 257
    &&& forall|i: int| 0 <= i < 257 ==> equal_row(#[trigger] a.rows@[i], b.rows@[i])
}
fn same(a: &[u64], b: &[u64]) -> (yes: bool)
    ensures yes == (a@ == b@),
{
    if a.len() != b.len() { return false; }
    let mut i = 0;
    while i < a.len()
        invariant i <= a.len(), a.len() == b.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == b@[j],
        decreases a.len() - i,
    {
        if a[i] != b[i] { return false; }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}
pub fn certify(a: &Arm, b: &Arm) -> (yes: bool)
    ensures yes == matched(a,b),
{
    if !same(&a.common,&b.common) || a.rows.len() != 257 || b.rows.len() != 257 {return false;}
    let mut i = 0;
    while i < 257
        invariant i <= 257, a.rows.len() == 257, b.rows.len() == 257,
            forall|j: int| 0 <= j < i ==> equal_row(#[trigger] a.rows@[j], b.rows@[j]),
        decreases 257 - i,
    {
        let x = &a.rows[i]; let y = &b.rows[i];
        if !same(&x.word,&y.word) || !same(&x.terminal,&y.terminal) {
            assert(!equal_row(a.rows@[i as int],b.rows@[i as int]));
            return false;
        }
        i += 1;
    }
    true
}

pub enum Decision { Hold, Byte(u8), Eof }
pub enum Event { Watched(u64), Act(Decision), Terminal(Seq<u64>) }
pub type Strategy<K> = spec_fn(K,Seq<u64>)->Decision;

pub open spec fn observed(word: Seq<u64>) -> Seq<Item<Event>> {
    word.map(|_i:int, token:u64| Item{token:Event::Watched(token), terminal:false})
}
pub open spec fn suffix(a: &Arm, d: Decision) -> Seq<Item<Event>> {
    match d {
        Decision::Hold => Seq::empty(),
        _ => {
            let i = match d {Decision::Byte(k) => k as int, _ => 256int};
            let row = a.rows@[i];
            seq![Item{token:Event::Act(d), terminal:false}] + observed(row.word@)
                + seq![Item{token:Event::Terminal(row.terminal@),terminal:true}]
        },
    }
}
pub open spec fn view<K>(a: &Arm, seed: K, policy: Strategy<K>, rule: Rule<K,Event>) -> Cut<Event> {
    let prior = observed(a.common@);
    let at_cut = cut(seed,rule,prior);
    if at_cut.done() { at_cut }
    else { cut(seed,rule,prior + suffix(a,policy(seed,a.common@))) }
}
pub proof fn branch_shape(a: &Arm,d: Decision)
    requires a.rows.len() == 257,
    ensures match d {
        Decision::Hold => suffix(a,d).len() == 0,
        _ => {
            let row = match d {Decision::Byte(b) => a.rows@[b as int], _ => a.rows@[256]};
            let s = suffix(a,d);
            &&& s.len() == row.word.len()+2
            &&& s[0] == Item{token:Event::Act(d),terminal:false}
            &&& s.last() == Item{token:Event::Terminal(row.terminal@),terminal:true}
            &&& forall|i:int| 0 <= i < row.word.len() ==> #[trigger] s[i+1] ==
                    Item{token:Event::Watched(row.word@[i]),terminal:false}
        }
    },
{}
// A public rule can stop during the common prefix, or before the receipt summary arrives.
pub proof fn receipt_visibility<K>(a: &Arm,d: Decision,seed: K,rule: Rule<K,Event>)
    requires a.rows.len() == 257, !(d is Hold),
    ensures ({
        let xs = observed(a.common@) + suffix(a,d);
        let seen = cut(seed,rule,xs);
        &&& seen.terminal == (seen.seen.len() == xs.len())
        &&& seen.terminal ==> seen.seen.last() == xs.last()
        &&& seen.seen.len() < xs.len() ==> forall|i:int| 0 <= i < seen.seen.len() ==>
                !(#[trigger] seen.seen[i].token is Terminal)
    }),
{
    let prior=observed(a.common@); let s=suffix(a,d); let xs=prior+s;
    let row=match d {Decision::Byte(b)=>a.rows@[b as int], _=>a.rows@[256]};
    branch_shape(a,d);
    assert forall|i:int| 0 <= i < xs.len()-1 implies !(#[trigger] xs[i].token is Terminal) && !xs[i].terminal by {
        if i < prior.len() { assert(xs[i]==prior[i]); }
        else if i==prior.len() {assert(xs[i]==s[0]);}
        else {
            let j = i-prior.len()-1;
            assert(0 <= j < row.word.len());
            assert(xs[i]==s[j+1]);
            assert(s[j+1]==Item{token:Event::Watched(row.word@[j]),terminal:false});
        }
    }
    assert(xs.last()==s.last());
    stopped_public_observer::shape(seed,rule,xs);
    let seen=cut(seed,rule,xs);
    if seen.seen.len()>0 {assert(seen.seen.last()==xs[seen.seen.len()-1]);}
    assert forall|i:int| 0 <= i < seen.seen.len() && seen.seen.len() < xs.len()
        implies !(#[trigger] seen.seen[i].token is Terminal) by {assert(seen.seen[i]==xs[i]);}
}
pub proof fn same_decision(a: &Arm,b: &Arm,d: Decision)
    requires matched(a,b), ensures suffix(a,d) == suffix(b,d),
{
    match d {
        Decision::Hold => {},
        Decision::Byte(k) => {assert(equal_row(a.rows@[k as int],b.rows@[k as int]));},
        Decision::Eof => {assert(equal_row(a.rows@[256],b.rows@[256]));},
    }
}
pub proof fn stopped<K>(a: &Arm,b: &Arm,seed: K,policy: Strategy<K>,rule: Rule<K,Event>)
    requires matched(a,b), ensures view(a,seed,policy,rule) == view(b,seed,policy,rule),
{
    same_decision(a,b,policy(seed,a.common@));
}
pub proof fn mass<K>(a: &Arm,b: &Arm,tickets: Law<K>,policy: Strategy<K>,
                     rule: Rule<K,Event>, test: spec_fn(K,Cut<Event>)->bool)
    requires matched(a,b),
    ensures expectation(tickets,|s:K| if test(s,view(a,s,policy,rule)){1nat}else{0nat}) ==
            expectation(tickets,|s:K| if test(s,view(b,s,policy,rule)){1nat}else{0nat}),
    decreases tickets.len(),
{
    if tickets.len() > 0 {
        stopped(a,b,tickets.last().0,policy,rule);
        mass(a,b,tickets.drop_last(),policy,rule,test);
    }
}
}
}
