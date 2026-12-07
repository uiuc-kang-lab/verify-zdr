//! A stopped public ballot on one arm's actual registered response call.
use stopped_issued_response::{Round, History, concrete_response_round as observer};
use response_header_choice as choice;
use choice::{Law, weight, expectation};
use choice::{Header, Menu, Source, Ticket};
use observer::{CommittedReturn, Public, RealReturn};
use confined_boundary::client;
use committed_application as ideal;
use owned_application as real;
use vstd::prelude::*;

verus! {

/// Only the selected public application event is inspected. The private poll can target another socket.
pub open spec fn returned<X>(selected: Option<Round<Public<X>>>) -> Option<Header<usize>> {
    match selected {
        Some(row) => match row.public {
            Public::Response(address,n,bytes) => Some(Header{address, requested:n as nat, bytes}),
            _ => None,
        },
        None => None,
    }
}

pub open spec fn ticket<X>(menu: Menu<usize>, bit: bool, row: Option<Round<Public<X>>>) -> Ticket<usize> {
    Ticket{menu, bit, returned:returned(row)}
}

/// The predeclared ordinal selects one full round, including Idle or a different event.
/// A history stopped before the ordinal cannot borrow an earlier or later response.
pub open spec fn selected<X>(history:History<Public<X>>,ordinal:nat)->Option<Round<Public<X>>> {
    if ordinal<history.len() {Some(history[ordinal as int])} else {None}
}
pub open spec fn stopped_vote<X>(menu: Menu<usize>, bit: bool, history: History<Public<X>>, ordinal: nat) -> nat {
    choice::vote(ticket(menu,bit,selected(history,ordinal)))
}

pub open spec fn source<H:real::Checkpoint>(m:Menu<usize>,bit:bool,a:RealReturn<H>) -> Source<usize> {
    let c=a.journal().rows().last();
    let completion = if a.published() {
        let p=c.work.unwrap().response().unwrap().produced();
        Some((c.socket,p.bytes().skip(10)))
    } else { None };
    Source{observed:ticket(m,bit,Some(a.row())),completion}
}

pub open spec fn committed<K:ideal::Checkpoint>(m:Menu<usize>,bit:bool,b:CommittedReturn<K>) -> Ticket<usize> {
    ticket(m,bit,Some(b.row()))
}

/// The private source witness uses the handler's own response plaintext, independently
/// of any answer which the private poll happened to deliver in the same round.
pub proof fn source_return<C:client::Primitives,H:real::Checkpoint,X>(
    m:Menu<usize>,bit:bool,a:RealReturn<H>,past:History<Public<X>>,
)
    requires a.valid::<C>(),
    ensures ({
        let s=source(m,bit,a); let c=a.journal().rows().last();
        let actual=Header{address:c.socket,requested:c.count.unwrap() as nat,bytes:c.bytes};
        &&& s.observed.returned==Some(actual) && actual.bytes==a.data()
        &&& stopped_vote(m,bit,past.push(observer::left_row::<X,H>(a)),past.len())==choice::vote(s.observed)
        &&& !a.published() ==> s.completion.is_none() && !s.qualified()
        &&& a.published() ==> ({
            let p=c.work.unwrap().response().unwrap();
            let body=p.produced().bytes().skip(10);
            &&& s.completion==Some((c.socket,body))
            &&& p.ciphertext().len()==body.len()+26 && body.len()<=a.cap()
            &&& actual.bytes==choice::prefix(body.len() as u32,actual.requested)
            &&& s.qualified()==(m.valid() && m.address==actual.address && m.cut==actual.requested
                && m.size(bit)==body.len())
        })
    }),
{
    let c=a.journal().rows().last();
    assert(a.journal().rows()[0]==c);
    assert(c.valid::<C>());
    if a.published() {
        c.header_bytes::<C>();
        let w=c.work.unwrap();let p=w.response().unwrap();let value=p.produced().bytes();
        assert(p.valid(w.order(),w.grant().unwrap()));
        assert(p.produced().valid(w.order().request(),w.order().ep().response));
        assert(10<=value.len()<=10+a.cap());
        let h=confined_boundary::offer::word_bytes(p.ciphertext().len() as u32);
        assert(w.response_write().unwrap().wire()==confined_boundary::effects::frame(p.ciphertext()));
        assert((h+p.ciphertext()).take(c.count.unwrap() as int) =~= h.take(c.count.unwrap() as int));
        assert(c.bytes==h.take(c.count.unwrap() as int));
        assert(h =~= choice::prefix(value.skip(10).len() as u32,4));
        assert(c.bytes =~= choice::prefix(value.skip(10).len() as u32,c.count.unwrap() as nat));
    }
}

/// A game refusal and a withheld choice both give an empty returned byte string.
/// The clipped chosen length predicts these bytes only on the actual Published return.
pub proof fn committed_return<C:client::Primitives,K:ideal::Checkpoint,X>(
    m:Menu<usize>,bit:bool,b:CommittedReturn<K>,past:History<Public<X>>,
)
    requires b.valid::<C>(),
    ensures ({
        let t=committed(m,bit,b);let r=b.record();let c=r.cut();let d=r.decision();
        let actual=Header{address:c.socket,requested:c.count.unwrap() as nat,bytes:c.bytes};
        &&& t.returned==Some(actual) && actual.bytes==b.data() && actual.address==d.socket()
        &&& stopped_vote(m,bit,past.push(observer::right_row::<X,K>(b)),past.len())==choice::vote(t)
        &&& r.result()!=Some(ideal::Outcome::Published) ==> actual.bytes.len()==0 && choice::vote(t)==0
        &&& r.result()==Some(ideal::Outcome::Published) ==> ({
            let n=d.body().unwrap(); let clipped=if n<=r.cap(){n}else{r.cap()};
            &&& d.body().is_some() && actual.bytes==choice::prefix(clipped,actual.requested)
            &&& choice::vote(t)==1 ==> (m.address==actual.address && m.cut==actual.requested)
        })
    }),
{
    let r=b.record();let c=r.cut();
    if c.initial_header() {
        let w=c.work.unwrap();let p=w.response().unwrap();
        let n=r.decision().body().unwrap(); let cap=r.cap();let clipped=if n<=cap{n}else{cap};
        c.header_bytes::<C>();
        assert(p.valid(w.order(),w.grant().unwrap()));
        assert(w.order().response_packet().len()==10+clipped);
        assert(w.response_write().unwrap().wire()==confined_boundary::effects::frame(p.ciphertext()));
        let h=confined_boundary::offer::word_bytes(p.ciphertext().len() as u32);
        assert((h+p.ciphertext()).take(c.count.unwrap() as int) =~= h.take(c.count.unwrap() as int));
        assert(c.bytes==h.take(c.count.unwrap() as int));
        assert(c.bytes =~= choice::prefix(clipped,c.count.unwrap() as nat));
    }
}

pub proof fn before_round<X>(m:Menu<usize>,bit:bool,h:History<Public<X>>,ordinal:nat)
    requires h.len()<=ordinal,
    ensures stopped_vote(m,bit,h,ordinal)==0,
{}

/// An independently addressed private return, including a genuine record, cannot change
/// the header ballot on an otherwise identical selected public event.
pub proof fn public_only<X>(m:Menu<usize>,bit:bool,a:Round<Public<X>>,b:Round<Public<X>>)
    requires a.public==b.public,
    ensures ticket(m,bit,Some(a))==ticket(m,bit,Some(b)),
        choice::vote(ticket(m,bit,Some(a)))==choice::vote(ticket(m,bit,Some(b))),
        choice::vote(ticket::<X>(m,bit,None))==0,
{}

/// Other and Idle reject even if a later response is accepted. The selected
/// round still supplies its actual physical return on every response attempt.
pub proof fn at_round<X>(m:Menu<usize>,bit:bool,past:History<Public<X>>,row:Round<Public<X>>,later:History<Public<X>>)
    ensures selected(past.push(row)+later,past.len())==Some(row),
        stopped_vote(m,bit,past.push(row)+later,past.len())==choice::vote(ticket(m,bit,Some(row))),
        !(row.public is Response) ==> stopped_vote(m,bit,past.push(row)+later,past.len())==0,
{}

/// A named ordinal is common to the experiment. Unreached calls retain their weight.
pub ghost struct Sample<T> {
    pub menu:Menu<usize>, pub bit:bool, pub past:History<Public>, pub call:Option<T>, pub later:History<Public>,
}

pub open spec fn source_trial<H:real::Checkpoint>(t:Sample<RealReturn<H>>,ordinal:nat) -> Source<usize> {
    match t.call {
        Some(a)=>source(t.menu,t.bit,a),
        None=>Source{observed:ticket(t.menu,t.bit,selected(t.past+t.later,ordinal)),completion:None},
    }
}
pub open spec fn committed_trial<K:ideal::Checkpoint>(t:Sample<CommittedReturn<K>>,ordinal:nat) -> Ticket<usize> {
    match t.call {Some(b)=>committed(t.menu,t.bit,b),None=>ticket(t.menu,t.bit,selected(t.past+t.later,ordinal))}
}
pub open spec fn real_score<H:real::Checkpoint>(t:Sample<RealReturn<H>>,ordinal:nat) -> nat {
    let full=match t.call {Some(a)=>t.past.push(observer::left_row::<(),H>(a)),None=>t.past};
    stopped_vote(t.menu,t.bit,full+t.later,ordinal)
}
pub open spec fn committed_score<K:ideal::Checkpoint>(t:Sample<CommittedReturn<K>>,ordinal:nat) -> nat {
    let full=match t.call {Some(b)=>t.past.push(observer::right_row::<(),K>(b)),None=>t.past};
    stopped_vote(t.menu,t.bit,full+t.later,ordinal)
}
pub open spec fn project<T,U>(rows:Law<T>, f:spec_fn(T)->U) -> Law<U> decreases rows.len() {
    if rows.len()==0 {Seq::empty()} else {
        let (t,w)=rows.last();
        project(rows.drop_last(),f).push((f(t),w))
    }
}
proof fn totals<T,U>(rows:Law<T>,f:spec_fn(T)->U,local:spec_fn(T)->nat,score:spec_fn(U)->nat)
    requires forall|j:int| 0<=j<rows.len() ==> #[trigger] local(rows[j].0)==score(f(rows[j].0)),
    ensures weight(rows)==weight(project(rows,f)),
        expectation(rows,local)==expectation(project(rows,f),score),
    decreases rows.len(),
{
    if rows.len()>0 {
        let t=rows.drop_last();let a=project(rows,f);let b=project(t,f);let (x,w)=rows.last();
        assert forall|j:int| 0<=j<t.len() implies #[trigger] local(t[j].0)==score(f(t[j].0))
            by {assert(t[j]==rows[j]);}
        totals(t,f,local,score);
        assert(a.drop_last() =~= b && a.last()==(f(x),w));
        assert(local(x)==score(f(x))) by {assert(rows.last()==rows[rows.len() as int-1]);}
    }
}

/// The final acceptance counts are evaluated on each arm's modeled full history.
/// The four external qualifications are the actual endpoint populations, ex-ante
/// experiment/choice, represented ideal fork law, and timely completeness of the allowed view.
pub proof fn registered_gap<S,V,T,C:client::Primitives,D:client::Primitives,
    H:real::Checkpoint,K:ideal::Checkpoint>(
    r:Law<Sample<RealReturn<H>>>,i:Law<Sample<CommittedReturn<K>>>,ordinal:nat,
    forks:Law<choice::Fork<S,V,T,usize>>,policy:choice::Policy<S,V,T,usize>,
)
    requires weight(r)>0,weight(i)>0,weight(forks)>0,
        forall|j:int| 0<=j<r.len() ==> ({let t=(#[trigger] r[j]).0;
            match t.call {Some(a)=>a.valid::<C>() && t.past.len()==ordinal,None=>true}}),
        forall|j:int| 0<=j<i.len() ==> ({let t=(#[trigger] i[j]).0;
            match t.call {Some(b)=>b.valid::<D>() && t.past.len()==ordinal,None=>true}}),
        choice::same_distribution(project(i,|t|committed_trial(t,ordinal)),choice::ideal_rows(forks)),
        choice::same_assignment(project(r,|t|source_trial(t,ordinal)),project(i,|t|committed_trial(t,ordinal))),
    ensures ({
        let w=weight(forks);let e=choice::exceptions(forks,policy);let rr=weight(r);let ii=weight(i);
        let y=expectation(r,|t|real_score(t,ordinal));let z=expectation(i,|t|committed_score(t,ordinal));
        let guaranteed=choice::floor(project(r,|t|source_trial(t,ordinal)));
        &&& 2*w*z <= ii*(w+e)
        &&& 2*w*y*ii + rr*ii*(w+e) >= 2*w*z*rr + 2*w*guaranteed*ii
    }),
{
    let rt=|t:Sample<RealReturn<H>>|source_trial(t,ordinal);
    let it=|t:Sample<CommittedReturn<K>>|committed_trial(t,ordinal);
    let rs=|t:Sample<RealReturn<H>>|real_score(t,ordinal);
    let is=|t:Sample<CommittedReturn<K>>|committed_score(t,ordinal);
    let v=|x:Ticket<usize>|choice::vote(x);
    let sv=|x:Source<usize>|choice::vote(x.observed);
    assert forall|j:int| 0<=j<r.len() implies #[trigger] rs(r[j].0)==sv(rt(r[j].0)) by {
        let t=r[j].0;
        if let Some(a)=t.call {
            source_return::<C,H,()>(t.menu,t.bit,a,t.past);
            at_round(t.menu,t.bit,t.past,observer::left_row::<(),H>(a),t.later);
        }
    }
    assert forall|j:int| 0<=j<i.len() implies #[trigger] is(i[j].0)==v(it(i[j].0)) by {
        let t=i[j].0;
        if let Some(b)=t.call {
            committed_return::<D,K,()>(t.menu,t.bit,b,t.past);
            at_round(t.menu,t.bit,t.past,observer::right_row::<(),K>(b),t.later);
        }
    }
    totals(r,rt,rs,sv);totals(i,it,is,v);
    choice::stopped_gap(project(r,rt),project(i,it),forks,policy);
}

/// Each return is evaluated independently. The observed socket and width must
/// match the nomination. The interval only constrains lengths on published rows.
pub proof fn interval_returns<C:client::Primitives,D:client::Primitives,H:real::Checkpoint,K:ideal::Checkpoint>(
    a:RealReturn<H>, b:CommittedReturn<K>, address:usize, cut:nat, lo:u32, hi:u32,
)
    requires a.valid::<C>(), b.valid::<D>(), lo<=hi<=confined_boundary::offer::MAX_APPLICATION,
        1<=cut<=choice::common_width(lo,hi),
        a.published() ==> ({
            let c=a.journal().rows().last();
            lo<=c.work.unwrap().response().unwrap().produced().bytes().skip(10).len()<=hi
        }),
        b.record().result()==Some(ideal::Outcome::Published) ==> ({
            let n=b.record().decision().body().unwrap();
            lo<=(if n<=b.record().cap(){n}else{b.record().cap()})<=hi
        }),
    ensures ({
        let r=a.journal().rows().last(); let i=b.record().cut();
        let expected=Some(Header{address,requested:cut,bytes:choice::prefix(lo,cut)});
        let left=choice::complete(returned(Some(a.row())),address,cut);
        let right=choice::complete(returned(Some(b.row())),address,cut);
        &&& left==(if a.published() && r.socket==address && r.count.unwrap()==cut {expected}else{None})
        &&& right==(if b.record().result()==Some(ideal::Outcome::Published)
            && i.socket==address && i.count.unwrap()==cut {expected}else{None})
    }),
{
    let m=Menu{address,cut,cap:hi,low:lo,high:hi};
    source_return::<C,H,()>(m,false,a,Seq::empty());
    committed_return::<D,K,()>(m,false,b,Seq::empty());
    if a.published() {
        let r=a.journal().rows().last();
        let n=r.work.unwrap().response().unwrap().produced().bytes().skip(10).len() as u32;
        choice::interval_guarantee(lo,n,hi,cut);
    }
    if b.record().result()==Some(ideal::Outcome::Published) {
        let n=b.record().decision().body().unwrap();
        let cap=b.record().cap();
        choice::interval_guarantee(lo,if n<=cap{n}else{cap},hi,cut);
    }
}
}
