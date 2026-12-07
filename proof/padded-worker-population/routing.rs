//! Bounded public routing over independently produced, ordered worker views.
use crate::{two,workers::{Test,Views}};
use vstd::prelude::*;

verus! {
pub struct Cursor {pub phase:nat,pub offset:nat}
pub struct Read {pub address:nat,pub budget:nat}
pub enum Answer {
    ZeroBudget,MissingWorker,Finished,Absent,NoApplication,
    // A short read observes the end of this phase. Filling the budget does not.
    Bytes(Seq<u8>,bool),
}
pub type Event=(Read,Answer);
pub type History=Seq<Event>;
pub struct Policy {
    pub choose:spec_fn(History)->Option<Read>,
    pub vote:spec_fn(History)->bool,
}
pub enum Slot {Absent,NoApplication,Present(Seq<u8>)}
pub open spec fn slot(v:two::View,phase:nat)->Slot {
    let data=if phase==0 {v.history.offer} else if phase==1 {v.history.first}
        else if phase==2 {v.history.second} else {
            match v.traffic {
                Some((request,response))=>if phase==3 {request} else {response},
                None=>None,
            }
        };
    if phase>=3 && v.traffic.is_none() {Slot::NoApplication}
    else {match data {None=>Slot::Absent,Some(bytes)=>Slot::Present(bytes)}}
}
pub open spec fn origin()->Cursor {Cursor{phase:0,offset:0}}
pub open spec fn initial(n:nat)->Seq<Cursor> {Seq::new(n,|_:int|origin())}
pub open spec fn answer(v:Views,c:Seq<Cursor>,q:Read)->Answer {
    if q.budget==0 {Answer::ZeroBudget}
    else if q.address>=v.len() {Answer::MissingWorker}
    else {
        let at=c[q.address as int];
        if at.phase>=5 {Answer::Finished} else {
            match slot(v[q.address as int],at.phase) {
                Slot::NoApplication=>Answer::NoApplication,
                Slot::Absent=>Answer::Absent,
                Slot::Present(bytes)=>{
                    let remain=bytes.skip(at.offset as int);
                    let short=remain.len()<q.budget;
                    Answer::Bytes(if short {remain} else {remain.take(q.budget as int)},short)
                },
            }
        }
    }
}
pub open spec fn next(c:Seq<Cursor>,q:Read,a:Answer)->Seq<Cursor> {
    let i=q.address as int;
    match a {
        Answer::Absent|Answer::NoApplication|Answer::Bytes(_,true)=>
            c.update(i,Cursor{phase:c[i].phase+1,offset:0}),
        Answer::Bytes(bytes,false)=>c.update(i,Cursor{phase:c[i].phase,offset:c[i].offset+bytes.len()}),
        _=>c,
    }
}
pub open spec fn valid(v:Views,c:Seq<Cursor>)->bool {
    v.len()==c.len() && forall|i:int|0<=i<v.len() ==> {
        let at=#[trigger] c[i];
        &&& at.phase<=5
        &&& if at.phase==5 {at.offset==0} else {
            match slot(v[i],at.phase) {
                Slot::Present(bytes)=>at.offset<=bytes.len(),
                _=>at.offset==0,
            }
        }
    }
}
pub proof fn initialized(v:Views) ensures valid(v,initial(v.len())) {}
pub proof fn progress(v:Views,c:Seq<Cursor>,q:Read)
    requires valid(v,c),
    ensures valid(v,next(c,q,answer(v,c,q))),
        forall|i:int|0<=i<c.len() && i!=q.address ==> next(c,q,answer(v,c,q))[i]==#[trigger] c[i],
        q.budget==0 || q.address>=v.len() ==> next(c,q,answer(v,c,q))==c,
{
    let a=answer(v,c,q);let d=next(c,q,a);
    assert forall|i:int|0<=i<v.len() implies {
        let at=#[trigger] d[i];
        &&& at.phase<=5
        &&& if at.phase==5 {at.offset==0} else {
            match slot(v[i],at.phase) {Slot::Present(bytes)=>at.offset<=bytes.len(),_=>at.offset==0}
        }
    } by {
        assert(c[i].phase<=5);
        if i==q.address && q.budget>0 && c[i].phase<5 {
            if let Slot::Present(bytes)=slot(v[i],c[i].phase) {
                assert(c[i].offset<=bytes.len());
            }
        }
    }
}
/// Resuming this address starts at the first unread byte; only EOF advances phases.
pub proof fn resumed(v:Views,c:Seq<Cursor>,q:Read,bytes:Seq<u8>)
    requires valid(v,c),q.address<v.len(),q.budget>0,c[q.address as int].phase<5,
        slot(v[q.address as int],c[q.address as int].phase)==Slot::Present(bytes),
    ensures ({
        let i=q.address as int;let at=c[i];let a=answer(v,c,q);
        let remain=(bytes.len()-at.offset) as nat;
        let size=if q.budget<remain {q.budget} else {remain};
        let end=(at.offset+size) as int;
        &&& a==Answer::Bytes(bytes.subrange(at.offset as int,end),size<q.budget)
        &&& next(c,q,a)[i]==if size<q.budget {Cursor{phase:at.phase+1,offset:0}}
            else {Cursor{phase:at.phase,offset:at.offset+size}}
    }),
{
    let at=c[q.address as int];let rest=bytes.skip(at.offset as int);
    assert(at.offset<=bytes.len());
    let size=if q.budget<rest.len(){q.budget}else{rest.len()};
    assert(rest.take(size as int) =~= bytes.subrange(at.offset as int,(at.offset+size) as int));
    if size==rest.len() {assert(rest.take(size as int) =~= rest);}
}
pub open spec fn run(v:Views,c:Seq<Cursor>,h:History,p:Policy,fuel:nat)->History decreases fuel {
    if fuel==0 {h} else {
        match (p.choose)(h) {
            None=>h,
            Some(q)=>{let a=answer(v,c,q);run(v,next(c,q,a),h.push((q,a)),p,(fuel-1) as nat)}
        }
    }
}
pub open spec fn observer(p:Policy,fuel:nat)->Test {
    |v:Views|(p.vote)(run(v,initial(v.len()),Seq::empty(),p,fuel))
}
// Compare only the data/metadata reached by one call. Arbitrary unread suffixes may differ.
pub open spec fn common(l:Views,r:Views,c:Seq<Cursor>,q:Read)->bool {
    if q.budget==0 {true} else if q.address>=l.len() || q.address>=r.len() {
        (q.address>=l.len())==(q.address>=r.len())
    } else {
        let at=c[q.address as int];
        at.phase>=5 || match (slot(l[q.address as int],at.phase),slot(r[q.address as int],at.phase)) {
            (Slot::Absent,Slot::Absent)|(Slot::NoApplication,Slot::NoApplication)=>true,
            (Slot::Present(x),Slot::Present(y))=>{
                let a=x.skip(at.offset as int);let b=y.skip(at.offset as int);
                let k=if a.len()<q.budget {a.len()}else{q.budget};
                let j=if b.len()<q.budget {b.len()}else{q.budget};
                (a.len()<q.budget)==(b.len()<q.budget) && a.take(k as int)==b.take(j as int)
            },
            _=>false,
        }
    }
}
pub proof fn same_prefix(l:Views,r:Views,c:Seq<Cursor>,q:Read)
    requires valid(l,c),valid(r,c),common(l,r,c,q),
    ensures answer(l,c,q)==answer(r,c,q),
{
    if q.budget>0 && q.address<l.len() && c[q.address as int].phase<5 {
        let at=c[q.address as int];
        if let (Slot::Present(x),Slot::Present(y))=
                (slot(l[q.address as int],at.phase),slot(r[q.address as int],at.phase)) {
            let a=x.skip(at.offset as int);let b=y.skip(at.offset as int);
            assert(a.take(a.len() as int) =~= a);assert(b.take(b.len() as int) =~= b);
        }
    }
}
// It suffices to compare the addresses actually selected on the first run.
pub open spec fn compatible(l:Views,r:Views,c:Seq<Cursor>,h:History,p:Policy,fuel:nat)->bool decreases fuel {
    if fuel==0 {true} else {
        match (p.choose)(h) {
            None=>true,
            Some(q)=>{let a=answer(l,c,q);common(l,r,c,q) &&
                compatible(l,r,next(c,q,a),h.push((q,a)),p,(fuel-1) as nat)}
        }
    }
}
pub proof fn causal(l:Views,r:Views,c:Seq<Cursor>,h:History,p:Policy,fuel:nat)
    requires valid(l,c),valid(r,c),compatible(l,r,c,h,p,fuel),
    ensures run(l,c,h,p,fuel)==run(r,c,h,p,fuel),
    decreases fuel,
{
    if fuel>0 {
        if let Some(q)=(p.choose)(h) {
            same_prefix(l,r,c,q);progress(l,c,q);progress(r,c,q);
            let a=answer(l,c,q);causal(l,r,next(c,q,a),h.push((q,a)),p,(fuel-1) as nat);
        }
    }
}
}
