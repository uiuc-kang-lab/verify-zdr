use crate::first::flight_history::query_driver::{self as driver, Call, Input};
use vstd::prelude::*;

verus! {
#[derive(Clone,Copy)]
pub enum Class { First(bool), Responder(bool), Application(bool) }

pub struct Source {
    pub before:Seq<Call>, pub selected:Option<Input>, pub limits:[usize;7], pub horizon:Option<usize>,
}

pub struct Return { pub call:Call, pub class:Class, pub source:Option<Source> }

pub open spec fn source(p:Option<Permit>) -> Option<Source> {
    match p {None=>None, Some(t)=>Some(Source{
        before:t.before,selected:t.selected,limits:t.limits,horizon:t.horizon,
    })}
}

pub open spec fn calls(done:Seq<Return>) -> Seq<Call> {
    Seq::new(done.len(),|i:int| done[i].call)
}

pub open spec fn extends(before:Seq<Return>,after:Seq<Return>) -> bool {
    before==after || (after.len()>0 && after==before.push(after.last()))
}

pub proof fn finish(before:Seq<Return>,row:Return)
    ensures calls(before.push(row))==calls(before).push(row.call),
{
    assert(calls(before.push(row)) =~= calls(before).push(row.call));
}

pub struct Permit {
    pub before: Seq<Call>,
    pub done: Seq<Return>,
    pub selected: Option<Input>,
    pub limits:[usize;7],
    pub horizon:Option<usize>,
}

impl Permit {
    pub open spec fn valid(self) -> bool {
        &&& crate::covered(self.before,self.limits)
        &&& self.horizon matches Some(k) ==> self.before.len()<k
        &&& self.selected matches Some(ch) ==> driver::traffic(ch)
            && driver::calls(self.before,ch)<self.limits@[crate::first::flight_history::ordinal(ch) as int]
    }
}

pub open spec fn admits(p:Option<Permit>,log:Seq<Call>,done:Seq<Return>,ch:Option<Input>) -> bool {
    p matches Some(t) ==> t.valid() && t.before==log && t.done==done
        && (ch.is_some() ==> t.selected==ch)
}

pub struct Open {
    pub done: Seq<Return>,
    pub issued: Seq<Call>,
    pub current: Call,
    pub epochs: nat,
    pub attempts: nat,
    pub permit: Option<Permit>,
}

impl Open {
    pub open spec fn qualified(self) -> bool {
        &&& driver::traffic(self.current.channel)
        &&& self.issued==calls(self.done).push(self.current)
        &&& forall|ch:Input| #[trigger] driver::calls(self.issued,ch)<=driver::cap(ch,self.epochs,self.attempts)
        &&& admits(self.permit,calls(self.done),self.done,Some(self.current.channel))
        &&& self.permit matches Some(t) ==> crate::covered(self.issued,t.limits)
            && (t.horizon matches Some(k) ==> self.issued.len()<=k)
    }
}

pub proof fn enter(x:Open)
    requires driver::traffic(x.current.channel), x.issued==calls(x.done).push(x.current),
        forall|ch:Input| #[trigger] driver::calls(x.issued,ch)<=driver::cap(ch,x.epochs,x.attempts),
        admits(x.permit,calls(x.done),x.done,Some(x.current.channel)),
    ensures x.qualified(),
{
    assert(x.issued.drop_last() =~= calls(x.done));
    if let Some(t)=x.permit {
        assert forall|ch:Input| driver::traffic(ch) implies
            #[trigger] driver::calls(x.issued,ch)<=t.limits@[crate::first::flight_history::ordinal(ch) as int] by {
            assert(driver::calls(t.before,ch)<=t.limits@[crate::first::flight_history::ordinal(ch) as int]);
        }
    }
}

// A finite synchronous prefix consists of completed pairs followed by at most one issue.
pub enum Event {
    Issue(Call), Return(Return),
}

pub open spec fn pairs(done:Seq<Return>) -> Seq<Event>
    decreases done.len(),
{
    if done.len()==0 {Seq::empty()}
    else { pairs(done.drop_last()).push(Event::Issue(done.last().call)).push(Event::Return(done.last())) }
}

pub open spec fn transcript(done:Seq<Return>, pending:Option<Call>) -> Seq<Event> {
    match pending {Some(c)=>pairs(done).push(Event::Issue(c)),None=>pairs(done)}
}

proof fn pairs_at(rows:Seq<Return>, j:int)
    ensures pairs(rows).len()==2*rows.len(),
        0<=j<2*rows.len() ==> pairs(rows)[j]==if j%2==0 {
            Event::Issue(rows[j/2].call)
        } else {Event::Return(rows[j/2])},
    decreases rows.len(),
{
    if rows.len()>0 {
        pairs_at(rows.drop_last(),j);
        if 0<=j<2*rows.drop_last().len() {
            assert(rows.drop_last()[j/2]==rows[j/2]);
        } else if 0<=j<2*rows.len() {
            assert(rows.last()==rows[j/2]);
        }
    }
}

pub open spec fn correct_kind(row:Return) -> bool {
    match row.class {
        Class::First(_) => row.call.channel==Input::InitiatorFirst,
        Class::Responder(_) => row.call.channel==Input::ResponderFlight,
        Class::Application(_) => driver::traffic(row.call.channel)
            && row.call.channel!=Input::InitiatorFirst && row.call.channel!=Input::ResponderFlight,
    }
}

pub proof fn completed(x:Open, row:Return)
    requires x.qualified(), row.call==x.current, correct_kind(row), row.source==source(x.permit),
    ensures calls(x.done.push(row))==x.issued,
        transcript(x.done.push(row),None)==transcript(x.done,Some(x.current)).push(Event::Return(row)),
        transcript(x.done,Some(x.current)).len()==2*x.done.len()+1,
        transcript(x.done,Some(x.current)).last() == Event::Issue(x.current),
{
    finish(x.done,row);
    assert(x.done.push(row).drop_last() =~= x.done);
    pairs_at(x.done,0);

}

pub open spec fn event(x:Open, index:nat) -> Event {
    let i = (index / 2) as int;
    if index % 2 == 0 { Event::Issue(x.issued[i]) } else { Event::Return(x.done[i]) }
}

pub open spec fn prefix_issued(x:Open,k:nat) -> Seq<Call> { x.issued.take(((k+1)/2) as int) }
pub open spec fn prefix_returned(x:Open,k:nat) -> Seq<Return> { x.done.take((k/2) as int) }

proof fn count_take(s:Seq<Call>,n:int,ch:Input)
    requires 0<=n<=s.len(),
    ensures driver::calls(s.take(n),ch)<=driver::calls(s,ch),
    decreases s.len(),
{
    if n==s.len() { assert(s.take(n) =~= s); }
    else { count_take(s.drop_last(),n,ch); assert(s.drop_last().take(n) =~= s.take(n)); }
}

pub proof fn prefix(x:Open,k:nat,ch:Input)
    requires x.qualified(), k<=2*x.done.len()+1, driver::traffic(ch),
    ensures
        prefix_issued(x,k).len()==(k+1)/2,
        prefix_returned(x,k).len()==k/2,
        calls(prefix_returned(x,k))==prefix_issued(x,k).take((k/2) as int),
        k>0 ==> event(x,(k-1) as nat)==transcript(x.done,Some(x.current))[k-1],
        k%2==0 ==> prefix_issued(x,k)==calls(prefix_returned(x,k)),
        k%2==1 ==> prefix_issued(x,k)==calls(prefix_returned(x,k)).push(prefix_issued(x,k).last())
            && (event(x,(k-1) as nat) matches Event::Issue(c) && c==prefix_issued(x,k).last()),
        driver::calls(prefix_issued(x,k),ch)<=driver::cap(ch,x.epochs,x.attempts),
        x.permit matches Some(t) ==> driver::calls(prefix_issued(x,k),ch)<=t.limits@[crate::first::flight_history::ordinal(ch) as int]
            && (t.horizon matches Some(total) ==> prefix_issued(x,k).len()<=total),
        k==2*x.done.len()+1 ==> prefix_issued(x,k)==x.issued && prefix_returned(x,k)==x.done
            && prefix_issued(x,k).last()==x.current,
{
    pairs_at(x.done,k-1);
    assert((k+1)/2 <= x.issued.len());
    assert(calls(prefix_returned(x,k)) =~= prefix_issued(x,k).take((k/2) as int));
    if k%2==0 { assert(prefix_issued(x,k) =~= calls(prefix_returned(x,k))); }
    else { assert(prefix_issued(x,k) =~= calls(prefix_returned(x,k)).push(prefix_issued(x,k).last())); }
    count_take(x.issued,((k+1)/2) as int,ch);
    if k==2*x.done.len()+1 {
        assert(prefix_issued(x,k) =~= x.issued);
        assert(prefix_returned(x,k) =~= x.done);
    }
}
}
