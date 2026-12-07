use alloc::vec::Vec;
use vstd::prelude::*;
use crate::cursor::Input;
use crate::observer::{self, Local, Route, Notice, Event, Row, labels, local, route, recover, change};
use crate::ring::Ring;

verus! {

pub enum Outcome { Foreign, Invalid, NoRoom, ShortOutput, Accepted, Returned(usize) }
pub struct Lane { owner:Route, q:Ring, pending:usize, shut:bool, end:bool }

pub open spec fn backlog(l:Local) -> Seq<u8> {l.sent.skip(l.used as int)}
pub open spec fn bytes(n:Notice) -> nat {match n {
    Notice::Commit(_,b) => b.len(), Notice::Read(_,k) => k, _ => 0,
}}

pub fn address(input:&Input) -> (r:Route)
    ensures r==route(input.notice()),
{
    match input {
        Input::Commit(r,_) | Input::Issue(r,_) | Input::Read(r,_) | Input::Shut(r) | Input::Eof(r) => *r,
    }
}

impl Lane {
    pub closed spec fn owner(&self) -> Route {self.owner}
    pub closed spec fn capacity(&self) -> nat {self.q.capacity()}
    pub closed spec fn holds(&self,l:Local) -> bool {
        &&& self.q.valid() && l.used<=l.sent.len() && self.q.unread()==backlog(l)
        &&& self.pending==l.pending && self.shut==l.shut && self.end==l.end
    }
    pub fn new(owner:Route, store:Vec<u8>) -> (lane:Self)
        requires store.len()>0,
        ensures lane.owner()==owner, lane.capacity()==store.len(), lane.holds(observer::empty()),
    {
        assert(backlog(observer::empty()) =~= Seq::<u8>::empty());
        Self{owner,q:Ring::new(store),pending:0,shut:false,end:false}
    }

    // The output buffer belongs to the caller and only a successful read can modify it.
    // Capacity failures leave the state available for replay using the same prefix.
    pub fn apply(&mut self,input:&Input,out:&mut[u8],Ghost(l):Ghost<Local>) -> (result:(Outcome,usize))
        requires old(self).holds(l),
        ensures final(self).owner()==old(self).owner(), final(self).capacity()==old(self).capacity(),
            ({let n=input.notice(); let here=route(n)==old(self).owner(); let e=recover(l,n);
              let cap=old(self).capacity(); let len=backlog(l).len(); let steps=result.1;
              &&& match result.0 {
                Outcome::Foreign => !here,
                Outcome::Invalid => here && e.is_none(),
                Outcome::NoRoom => here && e.is_some() && n is Commit && n->Commit_1.len()+len>cap,
                Outcome::ShortOutput => here && e.is_some() && n is Read && n->Read_1>old(out).len(),
                Outcome::Accepted => here && e.is_some() && !(n is Read) && steps==bytes(n)
                    && final(self).holds(change(l,route(n),n)),
                Outcome::Returned(k) => here && e.is_some() && n is Read && k==n->Read_1 && steps==k
                    && e==Some(Event::Read(route(n),final(out)@.take(k as int)))
                    && final(out)@.skip(k as int)==old(out)@.skip(k as int)
                    && final(self).holds(change(l,route(n),n)),
              }
              &&& !(result.0 is Accepted || result.0 is Returned) ==> steps==0 && *final(self)==*old(self)
              &&& !(result.0 is Returned) ==> final(out)@==old(out)@
            }),
    {
        let r=address(input);
        if r.id!=self.owner.id || r.to_service!=self.owner.to_service {return (Outcome::Foreign,0);}
        match input {
            Input::Commit(_,data)=>{
                if self.shut || data.len()==0 {return (Outcome::Invalid,0);}
                if data.len()>self.q.free(){return (Outcome::NoRoom,0);}
                let n=self.q.append(data.as_slice());
                assert((l.sent+data@).skip(l.used as int) =~= backlog(l)+data@);
                (Outcome::Accepted,n)
            },
            Input::Issue(_,n)=>{
                if self.end || self.pending!=0 || *n==0 {return (Outcome::Invalid,0);}
                self.pending=*n;
                (Outcome::Accepted,0)
            },
            Input::Read(_,n)=>{
                if *n==0 || *n>self.pending || *n>self.q.length(){return (Outcome::Invalid,0);}
                if *n>out.len(){return (Outcome::ShortOutput,0);}
                let steps=self.q.drain(*n,out);
                self.pending=0;
                proof {
                    assert(backlog(l).take(*n as int) =~= l.sent.subrange(l.used as int,l.used+*n));
                    assert(backlog(l).skip(*n as int) =~= l.sent.skip(l.used+*n));
                    assert(out@.take(*n as int) =~= backlog(l).take(*n as int));
                    assert(out@.skip(*n as int) =~= old(out)@.skip(*n as int));
                }
                (Outcome::Returned(*n),steps)
            },
            Input::Shut(_)=>{
                if self.shut {return (Outcome::Invalid,0);}
                self.shut=true;
                (Outcome::Accepted,0)
            },
            Input::Eof(_)=>{
                if self.end || !self.shut || self.pending==0 || self.q.length()!=0{return (Outcome::Invalid,0);}
                self.pending=0;
                self.end=true;
                (Outcome::Accepted,0)
            },
        }
    }
}

// A valid source batch and space for the reached unread bytes suffice; total lifetime
// traffic may exceed the provisioned space arbitrarily many times.
pub fn replay(lane:&mut Lane,input:&Input,out:&mut[u8],Ghost(h):Ghost<Seq<Row>>,Ghost(row):Ghost<Row>)
    -> (done:(Outcome,usize))
    requires observer::valid(h.push(row)), input.notice()==observer::erase(row.event),
        route(input.notice())==old(lane).owner(),
        old(lane).holds(local(labels(h),old(lane).owner())),
        backlog(local(labels(h.push(row)),old(lane).owner())).len()<=old(lane).capacity(),
        old(out).len()>=old(lane).capacity(),
    ensures final(lane).owner()==old(lane).owner(), final(lane).capacity()==old(lane).capacity(),
        final(lane).holds(local(labels(h.push(row)),old(lane).owner())),
        done.1==bytes(input.notice()),
        match row.event {
            Event::Read(_,b) => done.0 is Returned && done.0->Returned_0==b.len()
                && final(out)@.take(b.len() as int)==b && final(out)@.skip(b.len() as int)==old(out)@.skip(b.len() as int),
            _=>done.0 is Accepted && final(out)@==old(out)@,
        },
{
    let ghost r=lane.owner();
    let ghost l=local(labels(h),r);
    let ghost n=input.notice();
    let ghost after=local(labels(h.push(row)),r);
    proof {
        lane.q.fits();
        assert(backlog(l).len()<=lane.capacity());
        assert(h.push(row).drop_last() =~= h);
        assert(labels(h.push(row)) =~= labels(h).push(n));
        assert(labels(h.push(row)).drop_last() =~= labels(h));
        assert(after==change(l,r,n));
        observer::next(h.push(row));
        assert(recover(l,n)==Some(row.event));
        match n {
            Notice::Commit(_,b)=>{
                assert((l.sent+b).skip(l.used as int) =~= backlog(l)+b);
                assert(backlog(l).len()+b.len()<=lane.capacity());
            },
            Notice::Read(_,k)=>{assert(k<=backlog(l).len());},
            _=>{},
        }
    }
    let result=lane.apply(input,out,Ghost(l));
    proof {
        match result.0 {
            Outcome::NoRoom=>{assert(false);}, Outcome::ShortOutput=>{assert(false);},
            Outcome::Returned(k)=>{assert(result.1==bytes(n));},
            Outcome::Accepted=>{assert(result.1==bytes(n));},
            _=>{assert(false);},
        }
    }
    result
}

pub open spec fn position(r:Route) -> int {2*r.id + if r.to_service {1int} else {0int}}

// The bank is provisioned by public lifetime id and direction. Exactly one lane
// receives the event. Rust's mutable slice borrow leaves every other lane intact.
pub fn dispatch(bank:&mut [Lane], input:&Input, out:&mut[u8], Ghost(h):Ghost<Seq<Row>>, Ghost(row):Ghost<Row>)
    -> (done:(Outcome,usize))
    requires observer::valid(h.push(row)), input.notice()==observer::erase(row.event),
        ({let r=route(input.notice()); let j=position(r);
          &&& 0<=j<old(bank).len() && old(bank)@[j].owner()==r
          &&& old(bank)@[j].holds(local(labels(h),r))
          &&& backlog(local(labels(h.push(row)),r)).len()<=old(bank)@[j].capacity()
          &&& old(out).len()>=old(bank)@[j].capacity()}),
    ensures ({
        let r=route(input.notice()); let j=position(r);
        &&& final(bank).len()==old(bank).len()
        &&& final(bank)@[j].owner()==r && final(bank)@[j].capacity()==old(bank)@[j].capacity()
        &&& final(bank)@[j].holds(local(labels(h.push(row)),r))
        &&& forall|i:int| 0<=i<old(bank).len() && i!=j ==> #[trigger] final(bank)@[i]==old(bank)@[i]
        &&& done.1==bytes(input.notice())
        &&& match row.event {
            Event::Read(_,b)=>done.0 is Returned && done.0->Returned_0==b.len()
                && final(out)@.take(b.len() as int)==b && final(out)@.skip(b.len() as int)==old(out)@.skip(b.len() as int),
            _=>done.0 is Accepted && final(out)@==old(out)@,
        }
    }),
{
    let r=address(input);
    let j=2*r.id + if r.to_service {1} else {0};
    replay(&mut bank[j],input,out,Ghost(h),Ghost(row))
}

pub open spec fn committed(rows:Seq<Row>) -> nat decreases rows.len() {
    if rows.len()==0 {0} else {committed(rows.drop_last()) + match rows.last().event {
        Event::Commit(_,b)=>b.len(), _=>0nat,
    }}
}
pub open spec fn consumed(rows:Seq<Row>) -> nat decreases rows.len() {
    if rows.len()==0 {0} else {consumed(rows.drop_last()) + match rows.last().event {
        Event::Read(_,b)=>b.len(), _=>0nat,
    }}
}
pub open spec fn model_steps(rows:Seq<Row>) -> nat decreases rows.len() {
    if rows.len()==0 {0} else {model_steps(rows.drop_last())+bytes(observer::erase(rows.last().event))}
}

pub open spec fn queued(ns:Seq<Notice>,routes:Seq<Route>) -> nat decreases routes.len() {
    if routes.len()==0 {0} else {queued(ns,routes.drop_last())+backlog(local(ns,routes.last())).len()}
}

proof fn queue_delta(ns:Seq<Notice>,n:Notice,bank:Seq<Route>)
    requires bank.no_duplicates(),
    ensures ({
        let r=route(n);
        let old=backlog(local(ns,r)).len();
        let new=backlog(change(local(ns,r),r,n)).len();
        if bank.contains(r) {queued(ns.push(n),bank)+old==queued(ns,bank)+new}
        else {queued(ns.push(n),bank)==queued(ns,bank)}
    }),
    decreases bank.len(),
{
    if bank.len()>0 {
        let prior=bank.drop_last();
        queue_delta(ns,n,prior);
        let a=bank.last();let r=route(n);
        assert(ns.push(n).drop_last() =~= ns);
        if a==r {
            assert(!prior.contains(r)) by {
                if prior.contains(r) {
                    let i=choose|i:int| 0<=i<prior.len() && prior[i]==r;
                    assert(bank[i]==bank[bank.len()-1]);
                }
            }
        } else {
            assert(change(local(ns,a),a,n)==local(ns,a));
        }
        assert(bank.contains(r) == (a==r || prior.contains(r))) by {
            if bank.contains(r) {
                let j=choose|j:int| 0<=j<bank.len() && bank[j]==r;
                if j<prior.len() {assert(prior[j]==r);}
            }
            if prior.contains(r) {let i=choose|i:int| 0<=i<prior.len() && prior[i]==r; assert(bank[i]==r);}
        }
    }
}
proof fn initially_empty(bank:Seq<Route>)
    ensures queued(Seq::<Notice>::empty(),bank)==0,
    decreases bank.len(),
{if bank.len()>0 {initially_empty(bank.drop_last());}}

pub proof fn cost(rows:Seq<Row>,bank:Seq<Route>)
    requires observer::valid(rows), bank.no_duplicates(),
        forall|i:int| 0<=i<rows.len() ==> bank.contains(route(observer::erase(#[trigger] rows[i].event))),
    ensures model_steps(rows)==observer::journal(rows).len(),
        model_steps(rows)==committed(rows)+consumed(rows),
        model_steps(rows)+queued(labels(rows),bank)==2*committed(rows),
        model_steps(rows)<=2*committed(rows),
    decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.drop_last();let ns=labels(p);let row=rows.last();
        let n=observer::erase(row.event);let r=route(n);let l=local(ns,r);
        assert forall|i:int| 0<=i<p.len() implies bank.contains(route(observer::erase(#[trigger] p[i].event))) by {
            assert(p[i]==rows[i]);
        }
        cost(p,bank);
        assert(rows[rows.len()-1]==row);
        assert(labels(rows) =~= ns.push(n));
        queue_delta(ns,n,bank);
        observer::backlog(p,r);
        observer::next(rows);
        match row.event {
            Event::Commit(_,b)=>{assert((l.sent+b).skip(l.used as int) =~= backlog(l)+b);},
            Event::Read(_,b)=>{assert(l.used+b.len()<=l.sent.len());},
            _=>{},
        }
    } else {
        assert(labels(rows) =~= Seq::<Notice>::empty());
        initially_empty(bank);
    }
}

pub open spec fn workspace(bank:Seq<Route>,cap:spec_fn(Route)->nat) -> nat decreases bank.len() {
    if bank.len()==0 {0} else {workspace(bank.drop_last(),cap)+cap(bank.last())}
}
proof fn occupancy(ns:Seq<Notice>,bank:Seq<Route>,cap:spec_fn(Route)->nat)
    requires forall|i:int| 0<=i<bank.len() ==> backlog(local(ns,#[trigger] bank[i])).len()<=cap(bank[i]),
    ensures queued(ns,bank)<=workspace(bank,cap),
    decreases bank.len(),
{
    if bank.len()>0 {
        let p=bank.drop_last();
        assert forall|i:int| 0<=i<p.len() implies backlog(local(ns,#[trigger] p[i])).len()<=cap(p[i]) by {
            assert(p[i]==bank[i]);
        }
        occupancy(ns,p,cap);
        assert(bank.last()==bank[bank.len()-1]);
    }
}

// In v1 b counts bytes delivered to protocol inputs. At a stop there may also
// be bytes in the addressed queues. These have incurred one copy, even though
// their read is absent and they cannot yet be charged as delivered.
pub proof fn protocol_input_budget(rows:Seq<Row>,bank:Seq<Route>,cap:spec_fn(Route)->nat,b:nat)
    requires observer::valid(rows), bank.no_duplicates(), consumed(rows)<=b,
        forall|i:int| 0<=i<rows.len() ==> bank.contains(route(observer::erase(#[trigger] rows[i].event))),
        forall|i:int| 0<=i<bank.len() ==> backlog(local(labels(rows),#[trigger] bank[i])).len()<=cap(bank[i]),
    ensures model_steps(rows)==2*consumed(rows)+queued(labels(rows),bank),
        model_steps(rows)<=2*b+workspace(bank,cap),
{
    cost(rows,bank);
    occupancy(labels(rows),bank,cap);
}
}
