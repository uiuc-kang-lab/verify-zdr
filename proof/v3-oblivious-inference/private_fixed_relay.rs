//! Python socket-operation shape for successful private-completion frames.
//! Kernel retries and retired host instructions are separate observables.
use vstd::prelude::*;
#[path="serial_service_proxy.rs"]
pub mod inner;
verus! {
pub enum Endpoint { Caller, Guest }
pub enum Kind { Receive, Send, Eof }
pub struct Call { pub side:Endpoint,pub kind:Kind,pub bytes:Seq<u8> }
pub struct Event {pub side:Endpoint,pub kind:Kind,pub width:nat}
pub open spec fn project(c:Call)->Event {Event{side:c.side,kind:c.kind,width:c.bytes.len()}}
pub open spec fn flip(s:Endpoint)->Endpoint {
    match s {Endpoint::Caller=>Endpoint::Guest,Endpoint::Guest=>Endpoint::Caller}
}
// Model each positive Python return by its actual bytes. A one-byte
// destination admits exactly one positive length, including on a short stream.
pub open spec fn valid(buf:Seq<u8>,off:nat,s:Endpoint,k:Kind,cs:Seq<Call>)->bool decreases cs.len() {
    if cs.len()==0 {off<=buf.len()} else {
        let c=cs.first();let n=c.bytes.len();
        &&& c.side==s && c.kind==k && n>0 && n<=1 && off+n<=buf.len()
        &&& c.bytes==buf.subrange(off as int,(off+n) as int)
        &&& valid(buf,off+n,s,k,cs.drop_first())
    }
}
pub proof fn unit(buf:Seq<u8>,off:nat,s:Endpoint,k:Kind,cs:Seq<Call>)
    requires valid(buf,off,s,k,cs),
    ensures off+cs.len()<=buf.len(),forall|i:int| 0<=i<cs.len() ==> ({
        let c=#[trigger] cs[i];project(c)==Event{side:s,kind:k,width:1}
            && c.bytes==buf.subrange(off+i,off+i+1)
    }),
    decreases cs.len(),
{
    if cs.len()>0 {
        assert(cs.first().bytes.len()==1);
        unit(buf,off+1,s,k,cs.drop_first());
        assert forall|i:int| 0<=i<cs.len() implies ({
            let c=#[trigger] cs[i];project(c)==Event{side:s,kind:k,width:1}
                && c.bytes==buf.subrange(off+i,off+i+1)
        }) by {if i>0 {assert(cs[i]==cs.drop_first()[i-1]);}}
    }
}
// The width includes the 4-byte header. Header validation takes place after
// the fourth successful receive; writes begin only after the full read.
pub open spec fn frame(wire:Seq<u8>,s:Endpoint,read:Seq<Call>,write:Seq<Call>)->bool {
    &&& valid(wire,0,s,Kind::Receive,read) && valid(wire,0,flip(s),Kind::Send,write)
    &&& write.len()>0 ==> read.len()==wire.len()
}
pub open spec fn event(s:Endpoint,width:nat,i:int)->Event {
    if i<width {Event{side:s,kind:Kind::Receive,width:1}}
    else {Event{side:flip(s),kind:Kind::Send,width:1}}
}
pub proof fn prefix(w:Seq<u8>,s:Endpoint,r:Seq<Call>,t:Seq<Call>)
    requires frame(w,s,r,t),
    ensures (r+t).len()<=2*w.len(),forall|i:int| 0<=i<(r+t).len() ==>
        project(#[trigger] (r+t)[i])==event(s,w.len(),i),
        forall|i:int| 0<=i<t.len() ==> (#[trigger] t[i]).bytes==r[i].bytes,
{
    unit(w,0,s,Kind::Receive,r);unit(w,0,flip(s),Kind::Send,t);
    assert forall|i:int| 0<=i<(r+t).len() implies
        project(#[trigger] (r+t)[i])==event(s,w.len(),i) by {
        if i<r.len() {assert((r+t)[i]==r[i]);} else {assert((r+t)[i]==t[i-r.len()]);}
    }
}
pub open spec fn public(w:nat,s:Endpoint)->Seq<Event> {
    Seq::new(2*w,|i:int|event(s,w,i))
}
pub proof fn paired(left:Seq<u8>,right:Seq<u8>,s:Endpoint,
                    a:Seq<Call>,b:Seq<Call>,c:Seq<Call>,d:Seq<Call>)
    requires frame(left,s,a,b),frame(right,s,c,d),left.len()==right.len(),
        (a+b).len()==(c+d).len(),
    ensures (a+b).map(|_:int,x:Call|project(x))==(c+d).map(|_:int,x:Call|project(x)),
{
    prefix(left,s,a,b);prefix(right,s,c,d);
    assert((a+b).map(|_:int,x:Call|project(x))=~=(c+d).map(|_:int,x:Call|project(x)));
}
pub struct Flight { pub wire:Seq<u8>,pub source:Endpoint,pub read:Seq<Call>,pub sent:Seq<Call> }
pub open spec fn complete(f:Flight)->bool {
    frame(f.wire,f.source,f.read,f.sent) && f.read.len()==f.wire.len() && f.sent.len()==f.wire.len()
}
pub open spec fn actual(f:Seq<Flight>)->Seq<Call> decreases f.len() {
    if f.len()==0 {seq![]} else {actual(f.drop_last())+f.last().read+f.last().sent}
}
pub open spec fn planned(f:Seq<Flight>)->Seq<Event> decreases f.len() {
    if f.len()==0 {seq![]} else {planned(f.drop_last())+public(f.last().wire.len(),f.last().source)}
}
pub proof fn preceding(f:Seq<Flight>)
    requires forall|i:int| 0<=i<f.len() ==> complete(#[trigger] f[i]),
    ensures actual(f).map(|_:int,x:Call|project(x))==planned(f),
    decreases f.len(),
{
    if f.len()>0 {
        let prev=f.drop_last();let e=f.last();
        assert forall|i:int| 0<=i<prev.len() implies complete(#[trigger] prev[i]) by {
            assert(prev[i]==f[i]);
        }
        preceding(prev);
        assert(e==f[f.len()-1]);
        prefix(e.wire,e.source,e.read,e.sent);
        assert(actual(f)==actual(prev)+(e.read+e.sent));
        assert forall|i:int| 0<=i<actual(f).len() implies
            project(#[trigger] actual(f)[i])==planned(f)[i] by {
            if i<actual(prev).len() {assert(actual(f)[i]==actual(prev)[i]);}
            else {assert(actual(f)[i]==(e.read+e.sent)[i-actual(prev).len()]);}
        }
        assert(actual(f).map(|_:int,x:Call|project(x))=~=planned(f));
    }
}
pub open spec fn widths(offer:nat)->Seq<nat> {seq![36nat,4+offer,52,52,158,16449,36]}
pub open spec fn sum(x:Seq<nat>)->nat decreases x.len() {
    if x.len()==0 {0} else {x.last()+sum(x.drop_last())}
}
pub proof fn exchange(offer:nat)
    requires 177<=offer<=12438,
    ensures sum(widths(offer))==16787+offer,2*sum(widths(offer))+2==33576+2*offer,
{
    reveal_with_fuel(sum,8);
}
}
