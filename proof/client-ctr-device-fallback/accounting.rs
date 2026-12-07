use vstd::prelude::*;

verus! {

// Lane zero is Linux getrandom. Lanes one through four are the linked device slots.
pub struct State { pub lane:int, pub remaining_calls:int, pub bytes:Seq<u8>, pub active:bool }
pub enum Event { Positive(Seq<u8>), Retry, Error, Unavailable, Refused }
pub open spec fn valid(s:State)->bool {
    0<=s.lane<=4 && s.bytes.len()<=48 &&
    (s.active ==> s.bytes.len()<48 && 1<=s.remaining_calls<=3)
}
pub open spec fn start()->State {
    State{lane:0,remaining_calls:3,bytes:Seq::empty(),active:true}
}
pub open spec fn permitted(s:State,e:Event)->bool {
    s.active && match e {
        Event::Positive(b)=>0<b.len() && s.bytes.len()+b.len()<=48,
        Event::Unavailable=>s.lane>0,
        _=>true,
    }
}
pub open spec fn next(s:State)->State {
    if s.lane==4 {State{active:false,..s}}
    else {State{lane:s.lane+1,remaining_calls:3,..s}}
}
pub open spec fn update(s:State,e:Event)->State {
    match e {
        Event::Positive(b)=>State{bytes:s.bytes+b,remaining_calls:3,active:s.bytes.len()+b.len()<48,..s},
        Event::Retry=>if s.remaining_calls>1 {State{remaining_calls:s.remaining_calls-1,..s}} else {next(s)},
        Event::Unavailable|Event::Error=>next(s),
        Event::Refused=>State{active:false,..s},
    }
}
pub open spec fn fee(e:Event)->nat {
    match e {Event::Positive(_)|Event::Retry|Event::Error=>1, _=>0}
}
pub open spec fn potential(s:State)->int {
    if s.active {3*(48-s.bytes.len()) + s.remaining_calls-3 + 3*(4-s.lane)} else {0}
}
pub proof fn one(s:State,e:Event)
    requires valid(s),permitted(s,e),
    ensures valid(update(s,e)),0<=potential(update(s,e)),fee(e)+potential(update(s,e))<=potential(s),
{ }

pub open spec fn ended(s:State,h:Seq<Event>)->State decreases h.len() {
    if h.len()==0 {s} else {update(ended(s,h.drop_last()),h.last())}
}
pub open spec fn legal(s:State,h:Seq<Event>)->bool decreases h.len() {
    h.len()==0 || legal(s,h.drop_last()) && permitted(ended(s,h.drop_last()),h.last())
}
pub open spec fn calls(h:Seq<Event>)->nat decreases h.len() {
    if h.len()==0 {0} else {calls(h.drop_last())+fee(h.last())}
}
pub open spec fn tape(h:Seq<Event>)->Seq<u8> decreases h.len() {
    if h.len()==0 {Seq::empty()} else {
        let prev=tape(h.drop_last());
        match h.last() {Event::Positive(b)=>prev+b,_=>prev}
    }
}
pub proof fn prefix(s:State,h:Seq<Event>)
    requires valid(s),legal(s,h),
    ensures valid(ended(s,h)),0<=potential(ended(s,h)),
        calls(h)+potential(ended(s,h))<=potential(s),ended(s,h).bytes==s.bytes+tape(h),
    decreases h.len(),
{
    if h.len()>0 {
        let p=h.drop_last();prefix(s,p);one(ended(s,p),h.last());
        assert(ended(s,h).bytes =~= s.bytes+tape(h));
    } else {assert(s.bytes =~= s.bytes+tape(h));}
}
pub proof fn combined(h:Seq<Event>)
    requires legal(start(),h),
    ensures calls(h)<=156,ended(start(),h).bytes==tape(h), ended(start(),h).bytes.len()<=48,
{
    prefix(start(),h);
    assert(start().bytes+tape(h) =~= tape(h));
}

// Caller-visible get_seed result only. Domain rows are completed source calls with the actual route.
// The caller can supply arbitrary nonnegative joint weights and arbitrary dependence.
pub struct Ticket {pub used_device_path:bool,pub published:Option<Seq<u8>>,pub weight:nat}
pub open spec fn vote(t:Ticket,direct_only:bool,test:spec_fn(Option<Seq<u8>>)->bool)->bool {
    test(if direct_only && t.used_device_path {None} else {t.published})
}
pub open spec fn wins(xs:Seq<Ticket>,d:bool,test:spec_fn(Option<Seq<u8>>)->bool)->nat decreases xs.len() {
    if xs.len()==0 {0} else {
        let t=xs.last();wins(xs.drop_last(),d,test)+if vote(t,d,test) {t.weight} else {0}
    }
}
pub open spec fn recovered(xs:Seq<Ticket>)->nat decreases xs.len() {
    if xs.len()==0 {0} else {
        let t=xs.last();recovered(xs.drop_last())+if t.used_device_path && t.published.is_some() {t.weight} else {0}
    }
}
pub proof fn fallback_charge(xs:Seq<Ticket>,test:spec_fn(Option<Seq<u8>>)->bool)
    ensures wins(xs,false,test)<=wins(xs,true,test)+recovered(xs),
        wins(xs,true,test)<=wins(xs,false,test)+recovered(xs),
        wins(xs,false,|p:Option<Seq<u8>>|p.is_some())==wins(xs,true,|p:Option<Seq<u8>>|p.is_some())+recovered(xs),
    decreases xs.len(),
{
    if xs.len()>0 {fallback_charge(xs.drop_last(),test);}
}
}
