use vstd::prelude::*;
use crate::multiplexed_session_relay as fifo;
use crate::stopped_public_observer::{Item,Cut,Rule,cut,step,prefix};
use crate::{fragment_driver,literal_observation::Full};
use crate::finite_oracle::{Law,expectation};

verus! {
#[derive(Copy,Clone,PartialEq,Eq)]
pub struct Route {pub id:usize,pub to_service:bool}

// Both views include the publicly generated commitment. Only returned data is erased.
pub enum Notice { Commit(Route,Seq<u8>), Issue(Route,nat), Read(Route,nat), Shut(Route), Eof(Route) }
pub enum Event { Commit(Route,Seq<u8>), Issue(Route,nat), Read(Route,Seq<u8>), Shut(Route), Eof(Route) }
pub open spec fn erase(x:Event)->Notice {match x {
    Event::Commit(r,b)=>Notice::Commit(r,b), Event::Issue(r,n)=>Notice::Issue(r,n),
    Event::Read(r,b)=>Notice::Read(r,b.len()), Event::Shut(r)=>Notice::Shut(r), Event::Eof(r)=>Notice::Eof(r)
}}
pub struct Local {pub sent:Seq<u8>,pub used:nat,pub pending:nat,pub shut:bool,pub end:bool}
pub open spec fn empty()->Local { Local{sent:Seq::empty(),used:0,pending:0,shut:false,end:false} }
pub open spec fn change(l:Local,r:Route,n:Notice)->Local {match n {
    Notice::Commit(s,b) if s==r=>Local{sent:l.sent+b,..l},
    Notice::Issue(s,k) if s==r=>Local{pending:k,..l},
    Notice::Read(s,k) if s==r=>Local{pending:0,used:l.used+k,..l},
    Notice::Shut(s) if s==r=>Local{shut:true,..l},
    Notice::Eof(s) if s==r=>Local{end:true,pending:0,..l},
    _=>l
}}
pub open spec fn local(h:Seq<Notice>,r:Route)->Local decreases h.len() {
    if h.len()==0 {empty()} else {change(local(h.drop_last(),r),r,h.last())}
}
pub open spec fn route(n:Notice)->Route { match n {
    Notice::Commit(r,_)|Notice::Read(r,_)|Notice::Issue(r,_)|Notice::Shut(r)|Notice::Eof(r)=>r
}}
pub open spec fn enabled(l:Local,n:Notice)->bool {match n {
    Notice::Commit(_,b)=>!l.shut && b.len()>0,
    Notice::Issue(_,k)=>!l.end && l.pending==0 && k>0,
    Notice::Read(_,k)=>0<k<=l.pending && l.used+k<=l.sent.len(),
    Notice::Shut(_)=>!l.shut,
    Notice::Eof(_)=>l.shut && !l.end && l.pending>0 && l.used==l.sent.len()
}}
pub open spec fn recover(l:Local,n:Notice)->Option<Event> {
    if !enabled(l,n) {None} else {Some(match n {
        Notice::Commit(r,b)=>Event::Commit(r,b), Notice::Issue(r,k)=>Event::Issue(r,k),
        Notice::Read(r,k)=>Event::Read(r,l.sent.subrange(l.used as int,l.used+k as int)),
        Notice::Shut(r)=>Event::Shut(r), Notice::Eof(r)=>Event::Eof(r),
    })}
}
pub struct Row {pub end:Seq<fifo::Byte>,pub event:Event}
pub open spec fn journal(rows:Seq<Row>)->Seq<fifo::Byte> {
    if rows.len()==0 {Seq::empty()}else{rows.last().end}
}
pub open spec fn labels(rows:Seq<Row>)->Seq<Notice> {rows.map(|_,r:Row|erase(r.event))}
pub open spec fn observed(rows:Seq<Row>)->Seq<Item<Event>> {rows.map(|_,r:Row|Item{token:r.event,terminal:false})}

// A positive completion binds the actual returned buffer to the new READ log,
// never to a guessed value or an assumed equality with an independent log.
pub open spec fn occurred(old:Seq<fifo::Byte>,new:Seq<fifo::Byte>,e:Event)->bool {match e {
    Event::Commit(r,b)=>fifo::batch(old,new,r.id,r.to_service,true,b),
    Event::Read(r,b)=>fifo::batch(old,new,r.id,r.to_service,false,b),
    _=>old==new
}}
pub open spec fn controls(l:Local,x:Event,t:Seq<fifo::Byte>)->bool {match x {
    Event::Read(_,b)=>0<b.len()<=l.pending,
    Event::Eof(r)=>l.shut && !l.end && l.pending>0 &&
        fifo::reads(t,r.id,r.to_service).len()==fifo::writes(t,r.id,r.to_service).len(),
    _=>enabled(l,erase(x))
}}
pub open spec fn valid(rows:Seq<Row>)->bool decreases rows.len() {
    if rows.len()==0 {true} else {
        let p=rows.drop_last();let x=rows.last();let prior=journal(p);let n=erase(x.event);
        &&& valid(p) && fifo::legal(x.end) && occurred(prior,x.end,x.event)
        &&& controls(local(labels(p),route(n)),x.event,prior)
    }
}
pub open spec fn matches(l:Local,t:Seq<fifo::Byte>,r:Route)->bool {
    l.sent==fifo::writes(t,r.id,r.to_service) && l.used==fifo::reads(t,r.id,r.to_service).len()
}
pub proof fn alignment(rows:Seq<Row>,r:Route)
    requires valid(rows),ensures matches(local(labels(rows),r),journal(rows),r),fifo::legal(journal(rows)),
    decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.drop_last();let x=rows.last();let t=journal(p);
        alignment(p,r);
        assert(labels(rows).drop_last() =~= labels(p));
        assert(labels(rows).last()==erase(x.event));
        match x.event {
            Event::Commit(s,b)=>{
                fifo::batch_projection(t,x.end,s.id,s.to_service,true,b,r.id,r.to_service,true);
                fifo::batch_projection(t,x.end,s.id,s.to_service,true,b,r.id,r.to_service,false);
            },
            Event::Read(s,b)=>{
                fifo::batch_projection(t,x.end,s.id,s.to_service,false,b,r.id,r.to_service,true);
                fifo::batch_projection(t,x.end,s.id,s.to_service,false,b,r.id,r.to_service,false);
            },
            _=>{}
        }
    }
}
pub proof fn next(rows:Seq<Row>)
    requires valid(rows),rows.len()>0,
    ensures ({let p=rows.drop_last();let e=rows.last().event;let n=erase(e);
        recover(local(labels(p),route(n)),n)==Some(e)}),
{
    let p=rows.drop_last();let x=rows.last();let e=x.event;let t=journal(p);let n=erase(e);
    let r=route(n);alignment(p,r);
    if let Event::Read(s,b)=e {
        fifo::batch_projection(t,x.end,s.id,s.to_service,false,b,s.id,s.to_service,true);
        fifo::batch_projection(t,x.end,s.id,s.to_service,false,b,s.id,s.to_service,false);
        fifo::directional(x.end,s.id,s.to_service);
        let before=fifo::reads(t,s.id,s.to_service);
        let committed=fifo::writes(t,s.id,s.to_service);
        assert(committed.take(before.len() as int+b.len())==before+b);
        assert((before+b).skip(before.len() as int) =~= b);
        assert(committed.take(before.len() as int+b.len()).skip(before.len() as int)
            =~= committed.subrange(before.len() as int,before.len() as int+b.len()));
    }
}

pub proof fn backlog(rows:Seq<Row>,r:Route)
    requires valid(rows),
    ensures ({let l=local(labels(rows),r);let t=journal(rows);
        &&& l.used<=l.sent.len()
        &&& l.sent.skip(l.used as int)==fifo::writes(t,r.id,r.to_service).skip(fifo::reads(t,r.id,r.to_service).len() as int)
    })
{alignment(rows,r);fifo::directional(journal(rows),r.id,r.to_service);}

// The exact prior write occurrence is identified by direction, connection lifetime and
// stream offset. Its witness precedes this entire returned batch, even for duplicate bytes.
pub proof fn byte_origin(rows:Seq<Row>,r:Route,b:Seq<u8>,i:int)
    requires valid(rows),rows.len()>0,rows.last().event==Event::Read(r,b),0<=i<b.len(),
    ensures ({let t=journal(rows);let old=journal(rows.drop_last());let at=old.len()+i;
        &&& t[at].value==b[i]
        &&& exists|j:int| 0<=j<old.len() && #[trigger]fifo::origin(t,at,j)
            && forall|k:int| #[trigger]fifo::origin(t,at,k) ==> k==j
    })
{
    let t=journal(rows);let old=journal(rows.drop_last());let at=old.len()+i;
    assert(fifo::batch(old,t,r.id,r.to_service,false,b));
    assert(fifo::matches(t[at],r.id,r.to_service,false));
    fifo::read_origin(t,at);
    let j=choose|j:int| fifo::origin(t,at,j) && forall|k:int| #[trigger]fifo::origin(t,at,k) ==> k==j;
    if j>=old.len() {
        let k=j-old.len();
        assert(0<=k<b.len() && old.len()+k==j);
        assert(fifo::matches(t[old.len()+k],r.id,r.to_service,false));
        assert(false);
    }
    assert(0<=j<old.len() && fifo::origin(t,at,j));
}

// Stopped replay requests only the next reduced notice; a pending cut needs no invented response.
pub open spec fn scan(h:Seq<Notice>,r:Rule<(),Event>)->Option<Cut<Event>> decreases h.len() {
    if h.len()==0 {Some(cut((),r,Seq::empty()))} else {
        let p=h.drop_last();let n=h.last();
        match scan(p,r) {None=>None,Some(c)=>if c.done(){Some(c)}else{
            match recover(local(p,route(n)),n) {
                None=>None,Some(e)=>Some(step((),r,c,Item{token:e,terminal:false}))
            }
        }}
    }
}
pub proof fn stopped(rows:Seq<Row>,r:Rule<(),Event>)
    requires valid(rows),
    ensures scan(labels(rows),r)==Some(cut((),r,observed(rows))),
    decreases rows.len(),
{
    if rows.len()==0 {
        assert(observed(rows) =~= Seq::<Item<Event>>::empty());
    } else {
        let p=rows.drop_last();stopped(p,r);next(rows);
        assert(labels(rows).drop_last() =~= labels(p));
        assert(observed(rows).drop_last() =~= observed(p));
        assert(labels(rows).last()==erase(rows.last().event));
        assert(observed(rows).last()==Item{token:rows.last().event,terminal:false});
    }
}
pub proof fn future(rows:Seq<Row>,r:Rule<(),Event>,i:int)
    requires valid(rows),0<=i<=rows.len(),
    ensures valid(rows.take(i)),scan(labels(rows.take(i)),r)==Some(cut((),r,observed(rows.take(i)))),
        ({let c=cut((),r,observed(rows.take(i)));c.done() ==> scan(labels(rows),r)==Some(c)}),
    decreases rows.len()-i,
{
    if i==rows.len(){assert(rows.take(i) =~= rows);}
    else{let p=rows.drop_last();future(p,r,i);assert(p.take(i) =~= rows.take(i));}
    stopped(rows.take(i),r);
    stopped(rows,r);
    assert(observed(rows.take(i)) =~= observed(rows).take(i));
    prefix((),r,observed(rows),i);
}

pub proof fn same_vote<T>(l:Law<T>,word:spec_fn(T)->Seq<Row>,r:Rule<(),Event>,vote:spec_fn(Cut<Event>)->nat)
    requires forall|i:int|0<=i<l.len() && (#[trigger]l[i]).1>0 ==> valid(word(l[i].0)),
    ensures expectation(l,|x:T|vote(cut((),r,observed(word(x)))))==
        expectation(l,|x:T|match scan(labels(word(x)),r){Some(c)=>vote(c),None=>0nat}),
    decreases l.len(),
{
    let left=|x:T|vote(cut((),r,observed(word(x))));
    let right=|x:T|match scan(labels(word(x)),r){Some(c)=>vote(c),None=>0nat};
    if l.len()>0 {
        let p=l.drop_last();let (a,n)=l.last();assert(l[l.len()-1]==(a,n));
        assert forall|i:int|0<=i<p.len() && (#[trigger]p[i]).1>0 implies valid(word(p[i].0)) by {assert(p[i]==l[i]);}
        same_vote(p,word,r,vote);
        assert(expectation(p,left)==expectation(p,right));
        if n>0{stopped(word(a),r);assert(left(a)==right(a));}
        else{assert(n*left(a)==0 && n*right(a)==0) by(nonlinear_arith) requires n==0;}
    }
}

pub open spec fn selected(e:Event,r:Route)->Option<Item<Full>> {match e {
    Event::Read(s,b) if s==r=>Some(fragment_driver::event(b)),
    Event::Eof(s) if s==r=>Some(fragment_driver::event(Seq::empty())),
    _=>None
}}
pub proof fn selected_return(rows:Seq<Row>,r:Route,offset:int)
    requires valid(rows),rows.len()>0,0<=offset<52,
        local(labels(rows.drop_last()),r).pending==fragment_driver::want(offset),
    ensures ({let x=rows.last().event;let n=erase(x);let p=rows.drop_last();
        let rebuilt=recover(local(labels(p),route(n)),n).unwrap();
        &&& selected(x,r)==selected(rebuilt,r)
        &&& selected(x,r) matches Some(it) ==> !it.terminal && it.token.bytes.len()<=fragment_driver::want(offset)
        &&& (x == Event::Eof(r)) ==> selected(x,r)==Some(fragment_driver::event(Seq::empty()))
    })
{next(rows);}

// A passive read-only observer retains just its genuine public read boundaries.
// Commit, issue, half-close and foreign events update the simulator but never
// add a stopping opportunity for this original policy.
pub open spec fn focus(h:Seq<Item<Event>>,owner:Route)->Seq<Item<Full>> decreases h.len() {
    if h.len()==0 {Seq::empty()} else {
        let before=focus(h.drop_last(),owner);
        match selected(h.last().token,owner){Some(x)=>before.push(x),None=>before}
    }
}
pub open spec fn passive(r:Rule<(),Full>,prior:Cut<Full>,owner:Route)->Rule<(),Event> {
    |_,h:Seq<Item<Event>>| crate::literal_observation::literal((),r,prior,focus(h,owner)).done()
}
pub proof fn original_stop(rows:Seq<Row>,owner:Route,r:Rule<(),Full>,prior:Cut<Full>)
    requires valid(rows),
    ensures ({
        let rule=passive(r,prior,owner);
        let mixed=cut((),rule,observed(rows));
        let expected=crate::literal_observation::literal((),r,prior,focus(observed(rows),owner));
        &&& scan(labels(rows),rule)==Some(mixed)
        &&& prior.seen+focus(mixed.seen,owner)==expected.seen
        &&& mixed.done()==expected.done() && !mixed.terminal
    }),
    decreases rows.len(),
{
    let rule=passive(r,prior,owner);
    let word=observed(rows);
    stopped(rows,rule);
    if rows.len()==0 {
        assert(word =~= Seq::<Item<Event>>::empty());assert(prior.seen+Seq::<Item<Full>>::empty() =~= prior.seen);
    } else {
        let p=rows.drop_last();let before=observed(p);let event=word.last();assert(!event.terminal);
        let previous=cut((),rule,before);
        let x=crate::literal_observation::literal((),r,prior,focus(before,owner));
        original_stop(p,owner,r,prior);
        assert(word.drop_last() =~= before);
        match selected(event.token,owner) {
            None=>{},
            Some(item)=>{
                assert(focus(word,owner).drop_last() =~= focus(before,owner));
                if !previous.done() {
                    assert((prior.seen+focus(previous.seen,owner)).push(item) =~=
                        prior.seen+focus(previous.seen,owner).push(item));
                }
            }
        }
        if !previous.done() {
            crate::stopped_public_observer::shape((),rule,before);
            assert(previous.seen =~= before);
            assert(previous.seen.push(event) =~= word);
        }
    }
}

// The cutoff for a positive returned batch is the current journal, which may
// include new commits that happened after the positive-demand Issue.
pub fn send(relay:&mut fifo::Relay,r:Route,src:&[u8],budget:usize,Ghost(h):Ghost<Seq<Row>>)->(n:usize)
    requires valid(h),journal(h)==old(relay).history(), !local(labels(h),r).shut,
    ensures n<=src.len() && n<=budget,
        n==0 ==> final(relay).history()==old(relay).history(),
        n>0 ==> valid(h.push(Row{event:Event::Commit(r,src@.take(n as int)),end:final(relay).history()}))
{
    proof {alignment(h,r);}
    let n=relay.send(r.id,r.to_service,src,budget);
    if n>0 {
        proof {assert(h.push(Row{event:Event::Commit(r,src@.take(n as int)),end:relay.history()}).drop_last() =~= h);}
    } else {proof {assert(relay.history() =~= journal(h));}}
    n
}
pub fn receive(relay:&mut fifo::Relay,r:Route,dst:&mut[u8],budget:usize,Ghost(h):Ghost<Seq<Row>>)->(n:usize)
    requires valid(h),journal(h)==old(relay).history(),
        0<old(dst).len()<=local(labels(h),r).pending,
    ensures n<=final(dst).len() && n<=budget,old(dst).len()==final(dst).len(),
        n==0 ==> final(relay).history()==old(relay).history(),
        n>0 ==> ({let e=Event::Read(r,final(dst)@.take(n as int));
            &&& valid(h.push(Row{event:e,end:final(relay).history()}))
            &&& recover(local(labels(h),r),Notice::Read(r,n as nat))==Some(e)
        })
{
    proof {alignment(h,r);}
    let n=relay.receive(r.id,r.to_service,dst,budget);
    if n>0 {
        proof {
            let e=Event::Read(r,dst@.take(n as int));
            let rows=h.push(Row{event:e,end:relay.history()});
            assert(rows.drop_last() =~= h);assert(valid(rows));next(rows);
        }
    } else {proof {assert(relay.history() =~= journal(h));}}
    n
}

}
