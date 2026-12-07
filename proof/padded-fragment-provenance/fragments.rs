//! Receiver-side attribution in an ordered public stream and its application cut.
use vstd::prelude::*;
use confined_boundary::stream::Raw;
use crate::{addressed::Address,demand as d,multiplexed_session_relay as r,pending,raw_experiment as app,
    raw_history as h,raw_source,wire_port};
verus! {
#[derive(Clone,Copy)]
pub struct Recipient {pub address:Address,pub epoch:u64,pub to_service:bool}
#[derive(Clone,Copy)]
pub struct Binding {pub recipient:Recipient,pub connection:usize}
pub open spec fn distinct(bindings:Seq<Binding>)->bool{
    &&& forall|i:int|0<=i<bindings.len() ==> (#[trigger] bindings[i]).recipient.address.socket==i
    &&& forall|i:int,j:int|0<=i<bindings.len() && 0<=j<bindings.len() &&
        (#[trigger] bindings[i]).connection==(#[trigger] bindings[j]).connection &&
        bindings[i].recipient.to_service==bindings[j].recipient.to_service ==> bindings[i].recipient==bindings[j].recipient
}
// The supplied table is the caller's enrolled mapping. The direction is part of the match.
pub fn receive(table:&[Binding],entry:usize,want:Recipient,relay:&mut r::Relay,dst:&mut[u8],demand:usize)->(n:Option<usize>)
    requires r::legal(old(relay).history()),distinct(table@),
    ensures r::legal(final(relay).history()),final(dst).len()==old(dst).len(),
        n.is_some()==(entry<table.len() && table@[entry as int].recipient==want),
        n matches Some(count) ==> count<=demand && count<=final(dst).len()
            && r::batch(old(relay).history(),final(relay).history(),table@[entry as int].connection,want.to_service,false,final(dst)@.take(count as int))
            && final(dst)@.skip(count as int)==old(dst)@.skip(count as int),
        n.is_none() ==> final(relay).history()==old(relay).history() && final(dst)@==old(dst)@,
{
    if entry>=table.len(){return None;}
    let b=table[entry];let a=b.recipient;
    if a.address.socket!=want.address.socket || a.address.attempt!=want.address.attempt || a.address.context!=want.address.context ||
        a.epoch!=want.epoch || a.to_service!=want.to_service{return None;}
    Some(relay.receive(b.connection,want.to_service,dst,demand))
}
// Audit labels apply to writes. A retained public byte must have been seen by
// the indicated cut. Independent per-byte labels allow multiple earlier intervals.
pub enum Source {Own(u8),Saved(int)}
pub open spec fn label(t:Seq<r::Byte>,w:int,s:Source)->bool{
    0<=w<t.len() && t[w].write && match s {
        Source::Own(b)=>t[w].value==b,
        Source::Saved(i)=>0<=i<w && t[i].value==t[w].value,
    }
}
pub open spec fn annotations(t:Seq<r::Byte>,log:Map<int,Source>)->bool{
    forall|w:int|0<=w<t.len() && (#[trigger] t[w]).write ==> log.contains_key(w) && label(t,w,log[w])
}
pub proof fn annotated_byte(t:Seq<r::Byte>,old:Seq<r::Byte>,b:Binding,actual:Seq<u8>,q:int,log:Map<int,Source>)
    requires r::legal(t),r::batch(old,t,b.connection,b.recipient.to_service,false,actual),0<=q<actual.len(),annotations(t,log),
    ensures ({
        let i=old.len()+q;
        exists|w:int| #[trigger] r::origin(t,i,w) && t[w].value==actual[q] && w<old.len()
            && (forall|j:int|#[trigger] r::origin(t,i,j) ==> j==w)
            && match log[w]{Source::Own(v)=>v==actual[q],Source::Saved(j)=>0<=j<w && t[j].value==actual[q]}
    }),
{
    let i=old.len()+q;assert(r::matches(t[i],b.connection,b.recipient.to_service,false));
    r::read_origin(t,i);
    let w=choose|w:int| #[trigger] r::origin(t,i,w) && forall|j:int|#[trigger] r::origin(t,i,j) ==> j==w;
    if w>=old.len(){assert(r::matches(t[old.len()+(w-old.len())],b.connection,b.recipient.to_service,false));}
    assert(label(t,w,log[w]));
}
// A single public policy sees the byte archive in disclosure order. The
// journal ordinals proving those disclosures stay outside its argument.
pub type Archive=Seq<u8>;
pub enum Part {Own(u8),Earlier(int)}
pub type Policy=spec_fn(Archive)->Seq<Part>;
pub open spec fn disclosed(t:Seq<r::Byte>,indices:Seq<int>,v:Archive)->bool{
    indices.len()==v.len() && forall|i:int|0<=i<v.len() ==> 0<=indices[i]<t.len() && (#[trigger] v[i])==t[indices[i]].value
}
pub open spec fn defined(v:Archive,plan:Seq<Part>)->bool{
    forall|i:int|0<=i<plan.len() ==> ((#[trigger] plan[i]) matches Part::Earlier(j) ==> 0<=j<v.len())
}
pub open spec fn selected(v:Archive,plan:Seq<Part>)->Seq<u8>{
    plan.map(|_,p:Part|match p{Part::Own(b)=>b,Part::Earlier(j)=>v[j]})
}
pub open spec fn tag(indices:Seq<int>,p:Part)->Source{
    match p{Part::Own(b)=>Source::Own(b),Part::Earlier(j)=>Source::Saved(indices[j])}
}
// An actual accepted write prefix from Relay::send needs exactly the labels
// chosen before the call. Choosing successive indices within one or multiple
// disclosed fragments covers replay and concatenation without exposing a frame oracle.
pub proof fn accepted(t:Seq<r::Byte>,old:Seq<r::Byte>,b:Binding,indices:Seq<int>,v:Archive,policy:Policy,n:nat)
    requires disclosed(old,indices,v),defined(v,policy(v)),n<=policy(v).len(),
        r::batch(old,t,b.connection,b.recipient.to_service,true,selected(v,policy(v)).take(n as int)),
    ensures forall|i:int|0<=i<n ==> #[trigger] label(t,old.len()+i,tag(indices,policy(v)[i]))
        && t[old.len()+i].value==selected(v,policy(v))[i]
        && (policy(v)[i] matches Part::Earlier(j) ==> indices[j]<old.len()),
{
    let plan=policy(v);let src=selected(v,plan);let bytes=src.take(n as int);
    assert forall|i:int|0<=i<n implies #[trigger] label(t,old.len()+i,tag(indices,plan[i]))
        && t[old.len()+i].value==src[i]
        && (plan[i] matches Part::Earlier(j) ==> indices[j]<old.len()) by {
        assert(r::matches(t[old.len()+i],b.connection,b.recipient.to_service,true));
        match plan[i]{Part::Earlier(j)=>{assert(v[j]==old[indices[j]].value);assert(t[indices[j]]==old[indices[j]]);},_=>{}}
    }
}
pub open spec fn record(prior:Map<int,Source>,cut:nat,n:nat,indices:Seq<int>,plan:Seq<Part>)->Map<int,Source> decreases n{
    if n==0{prior}else{record(prior,cut,(n-1) as nat,indices,plan).insert(cut+n-1,tag(indices,plan[n-1]))}
}
pub proof fn lookup(prior:Map<int,Source>,cut:nat,n:nat,indices:Seq<int>,plan:Seq<Part>,w:int)
    requires 0<=w<cut+n,
    ensures ({let next=record(prior,cut,n,indices,plan);
        &&& w<cut && prior.contains_key(w) ==> next.contains_key(w) && next[w]==prior[w]
        &&& cut<=w ==> next.contains_key(w) && next[w]==tag(indices,plan[w-cut])
    }),decreases n,
{if n>0 && w<cut+n-1{lookup(prior,cut,(n-1) as nat,indices,plan,w);}}
pub proof fn extend(t:Seq<r::Byte>,old:Seq<r::Byte>,w:int,s:Source)
    requires old.len()<=t.len(),t.take(old.len() as int)==old,label(old,w,s),
    ensures label(t,w,s),
{
    assert(t[w]==old[w]);if let Source::Saved(i)=s{assert(t[i]==old[i]);}
}
pub proof fn written(t:Seq<r::Byte>,old:Seq<r::Byte>,b:Binding,indices:Seq<int>,v:Archive,p:Policy,n:nat,prior:Map<int,Source>)
    requires annotations(old,prior),disclosed(old,indices,v),defined(v,p(v)),n<=p(v).len(),
        r::batch(old,t,b.connection,b.recipient.to_service,true,selected(v,p(v)).take(n as int)),
    ensures annotations(t,record(prior,old.len(),n,indices,p(v))),
{
    accepted(t,old,b,indices,v,p,n);let next=record(prior,old.len(),n,indices,p(v));
    assert forall|w:int|0<=w<t.len() && (#[trigger] t[w]).write implies next.contains_key(w) && label(t,w,next[w]) by{
        lookup(prior,old.len(),n,indices,p(v),w);
        if w<old.len(){assert(old[w]==t[w]);extend(t,old,w,prior[w]);}
        else{assert(label(t,old.len()+(w-old.len()),tag(indices,p(v)[w-old.len()])));}
    }
}
pub proof fn read_labels(t:Seq<r::Byte>,old:Seq<r::Byte>,b:Binding,actual:Seq<u8>,prior:Map<int,Source>)
    requires annotations(old,prior),r::batch(old,t,b.connection,b.recipient.to_service,false,actual),
    ensures annotations(t,prior),
{
    assert forall|w:int|0<=w<t.len() && (#[trigger] t[w]).write implies prior.contains_key(w) && label(t,w,prior[w]) by{
        if w<old.len(){assert(old[w]==t[w]);extend(t,old,w,prior[w]);}
        else{assert(r::matches(t[old.len()+(w-old.len())],b.connection,b.recipient.to_service,false));}
    }
}
pub proof fn common(p:Policy,v:Archive,u:Archive)
    requires v==u,
    ensures p(v)==p(u),selected(v,p(v))==selected(u,p(u)),
{}
pub proof fn other_epoch(bindings:Seq<Binding>,i:int,j:int)
    requires distinct(bindings),0<=i<bindings.len(),0<=j<bindings.len(),
        bindings[i].recipient.epoch!=bindings[j].recipient.epoch,bindings[i].recipient.to_service==bindings[j].recipient.to_service,
    ensures bindings[i].connection!=bindings[j].connection,
{}
pub open spec fn first_bad(actual:Seq<u8>,expected:Seq<u8>,i:int)->bool {
    &&& 0<=i<actual.len() && i<expected.len() && actual[i]!=expected[i]
    &&& actual.take(i)==expected.take(i)
}
pub proof fn first(actual:Seq<u8>,expected:Seq<u8>)
    requires actual.len()==expected.len(),actual!=expected,
    ensures exists|i:int|#[trigger] first_bad(actual,expected,i),
    decreases actual.len(),
{
    if actual.len()==0{assert(actual =~= expected);}
    let a=actual.drop_last();let e=expected.drop_last();
    if a==e {
        let i=actual.len()-1;
        assert(actual =~= a.push(actual.last()));assert(expected =~= e.push(expected.last()));
        assert(first_bad(actual,expected,i));
    }else{
        first(a,e);let i=choose|i:int|first_bad(a,e,i);
        assert(actual.take(i) =~= a.take(i));assert(expected.take(i) =~= e.take(i));
        assert(first_bad(actual,expected,i));
    }
}
// Physical byte admission to the public history is independent of the expected-frame check.
pub proof fn mismatch<S:Raw,T,K,B,C>(p:app::Runtime<T,K,B,C>,st:app::State<S,T,B>,tick:app::Tick<S,K,C>,k:wire_port::Read,
    cut:usize,demand:usize,actual:Vec<u8>,b:Binding,old:Seq<r::Byte>,t:Seq<r::Byte>,log:Map<int,Source>)
    requires b.recipient.address.socket==k.socket,r::legal(t),r::batch(old,t,b.connection,b.recipient.to_service,false,actual@),annotations(t,log),
        tick.observed==d::Observation::Raw(k,cut,demand,d::RawRow::Bytes(actual)),
        h::physical(p.observer,st.history,st.lanes,tick.after,tick.observed).is_some(),
        wire_port::query((p.memory)(st.core),pending::query(k))==Some(k),
        actual@!=st.lanes[k.socket as int].frame().subrange(cut as int,cut as int+actual.len()),
    ensures ({
        let i=k.socket as int;let n=app::step(p,st,tick).unwrap();let f=st.lanes[i].frame().subrange(cut as int,cut as int+actual.len());
        &&& app::step(p,st,tick).is_some() && n.actor==st.actor && n.core==st.core
        &&& n.history.last().public matches h::Event::Physical(v) && raw_source::observation(v)==tick.observed
        &&& n.history.last().private.len()==0 && h::project(n.history)==h::project(st.history)
        &&& n.lanes[i].failed() && !n.lanes[i].done() && n.lanes[i].prefix()==st.lanes[i].prefix()
        &&& n.lanes[i].received()==st.lanes[i].received()+actual@
        &&& exists|j:int|#[trigger] first_bad(actual@,f,j) && exists|w:int|#[trigger] r::origin(t,old.len()+j,w)
            && w<old.len() && t[w].value==actual@[j] && label(t,w,log[w])
        &&& forall|j:int|0<=j<n.lanes.len() && j!=i ==> #[trigger] n.lanes[j]==st.lanes[j]
    }),
{
    h::reached(p.observer,st.history,st.lanes,tick.after,tick.observed,p.config);
    let s=st.lanes[k.socket as int];let f=s.frame().subrange(cut as int,cut as int+actual.len());
    assert(cut as int+actual.len()<=s.frame().len());
    first(actual@,f);let j=choose|j:int| first_bad(actual@,f,j);
    annotated_byte(t,old,b,actual@,j,log);
    let w=choose|w:int| #[trigger] r::origin(t,old.len()+j,w) && t[w].value==actual@[j] && w<old.len();
    assert(label(t,w,log[w]));
}
pub proof fn terminal<S:Raw>(states:Seq<Seq<d::Lane<S>>>,calls:Seq<d::Call>,start:int,end:int,lane:int)
    requires d::history(states,calls),0<=start<=end<=calls.len(),0<=lane<states[start].len(),states[start][lane].failed(),
    ensures states[end].len()==states[start].len(),states[end][lane]==states[start][lane],
        end<calls.len() && calls[end].key.socket==lane ==> calls[end].observed is Idle,
    decreases end-start,
{
    if end>start{
        terminal(states,calls,start,end-1,lane);let c=calls[end-1];
        assert(d::edge(states[end-1],states[end],c.key,c.action,c.observed));
    }
    if end<calls.len(){let c=calls[end];assert(d::edge(states[end],states[end+1],c.key,c.action,c.observed));}
}

pub proof fn continuation<S:Raw,T,K,B,C>(p:app::Runtime<T,K,B,C>,s:app::State<S,T,B>,tick:app::Tick<S,K,C>,i:int)
    requires 0<=i<s.lanes.len(),s.lanes[i].failed(),
    ensures ({
        let out=app::step(p,s,tick);let choice=h::turn(p.observer,s.history).0;
        &&& out matches Some(n) ==> n.lanes.len()==s.lanes.len() && n.lanes[i]==s.lanes[i]
        &&& (choice matches Some((_,_,h::Choice::Receive(k))) && k.socket==i) ==> out.is_none()
        &&& (choice matches Some((_,_,h::Choice::Finish(k))) && k.socket==i) ==> out.is_none()
    }),
{
    if let Some((_,_,act))=h::turn(p.observer,s.history).0{
        match act{
            h::Choice::Receive(k) | h::Choice::Finish(k)=>{
                if app::step(p,s,tick).is_some(){
                    let a=if act is Receive{d::Action::Receive}else{d::Action::Finish};
                    assert(d::edge(s.lanes,tick.after,k,a,tick.observed));
                }
            },_=>{},
        }
    }
}
pub proof fn stopped_tail<S:Raw,T,K,B,C>(p:app::Runtime<T,K,B,C>,s:app::State<S,T,B>,tape:Seq<app::Tick<S,K,C>>,i:int)
    requires 0<=i<s.lanes.len(),s.lanes[i].failed(),
    ensures app::run(p,s,tape) matches Some((n,_)) ==> n.lanes.len()==s.lanes.len() && n.lanes[i]==s.lanes[i],
    decreases tape.len(),
{
    if tape.len()>0 && h::turn(p.observer,s.history).0.is_some(){
        if let Some(n)=app::step(p,s,tape[0]){continuation(p,s,tape[0],i);stopped_tail(p,n,tape.skip(1),i);}
    }
}
}
