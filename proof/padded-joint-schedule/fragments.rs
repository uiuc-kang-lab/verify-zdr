//! Returned service request reads on independently addressed live sockets.
use roster::{routing as r,workers::Views};
use vstd::prelude::*;
verus! {
pub enum Result { Data(Seq<u8>), Interrupted, Eof, Failed }
pub struct Call {pub socket:nat,pub capacity:nat,pub result:Result}
pub struct Reader {pub seen:Seq<u8>,pub stopped:bool}
pub type State=Seq<Reader>;

// This article begins after the handshake. Every input frame is already selected.
pub open spec fn prefix(slot:r::Slot,row:Reader)->bool {
    match slot {
        r::Slot::Present(frame)=>row.seen.len()<=frame.len() && frame.take(row.seen.len() as int)==row.seen,
        _=>false,
    }
}
pub open spec fn matched(v:Views,s:State)->bool {
    v.len()==s.len() && forall|i:int|0<=i<s.len() ==> #[trigger] prefix(r::slot(v[i],3),s[i])
}
pub open spec fn cursors(s:State)->Seq<r::Cursor> {
    s.map(|_:int,row:Reader|r::Cursor{phase:3,offset:row.seen.len()})
}
// The ARM64 request loop passes precisely the unfilled suffix to the read adapter.
pub open spec fn shaped(v:Views,s:State,c:Call)->bool {
    let i=c.socket as int;
    i<s.len() && !s[i].stopped && c.capacity>0 &&
    match r::slot(v[i],3) {
        r::Slot::Present(frame)=>s[i].seen.len()+c.capacity==frame.len() &&
            match c.result {Result::Data(b)=>0<b.len()<=c.capacity,_=>true},
        _=>false,
    }
}
pub open spec fn returned(v:Views,s:State,c:Call)->bool {
    shaped(v,s,c) && match (r::slot(v[c.socket as int],3),c.result) {
        (r::Slot::Present(frame),Result::Data(b))=>{
            let start=s[c.socket as int].seen.len() as int;
            b==frame.subrange(start,start+b.len())
        },
        _=>true,
    }
}
pub open spec fn apply(s:State,c:Call)->State {
    let i=c.socket as int;
    match c.result {
        Result::Data(b)=>s.update(i,Reader{seen:s[i].seen+b,stopped:false}),
        Result::Interrupted=>s,
        Result::Eof|Result::Failed=>s.update(i,Reader{seen:s[i].seen,stopped:true}),
    }
}
pub proof fn fragment(v:Views,s:State,c:Call)
    requires matched(v,s),returned(v,s,c),
    ensures matched(v,apply(s,c)),apply(s,c).len()==s.len(),
        forall|j:int|0<=j<s.len() && j!=c.socket ==> apply(s,c)[j]==#[trigger] s[j],
        match c.result {
            Result::Data(b)=>{
                let q=r::Read{address:c.socket,budget:b.len()};
                let a=r::answer(v,cursors(s),q);
                a==r::Answer::Bytes(b,false) && r::next(cursors(s),q,a)==cursors(apply(s,c))
            },
            Result::Interrupted=>apply(s,c)==s,
            _=>cursors(apply(s,c))==cursors(s) && apply(s,c)[c.socket as int].stopped,
        }
{
    let i=c.socket as int;let next=apply(s,c);
    let frame=match r::slot(v[i],3) {r::Slot::Present(f)=>f,_=>Seq::empty()};
    assert(prefix(r::slot(v[i],3),s[i]));
    match c.result {
        Result::Data(b)=>{
            let start=s[i].seen.len() as int;let end=start+b.len();
            assert(frame.take(end) =~= s[i].seen+b);
            assert(frame.skip(start).take(b.len() as int) =~= b);
            let q=r::Read{address:c.socket,budget:b.len()};
            let a=r::answer(v,cursors(s),q);
            assert(r::next(cursors(s),q,a) =~= cursors(next));
        },
        _=>{assert(cursors(next) =~= cursors(s));}
    }
    assert forall|j:int|0<=j<next.len() implies #[trigger] prefix(r::slot(v[j],3),next[j]) by {
        assert(prefix(r::slot(v[j],3),s[j]));
        if j!=i {assert(next[j]==s[j]);}
    }
}
pub open spec fn legal(v:Views,s:State,calls:Seq<Call>)->bool decreases calls.len() {
    calls.len()==0 || (returned(v,s,calls[0]) && legal(v,apply(s,calls[0]),calls.skip(1)))
}
pub open spec fn finish(s:State,calls:Seq<Call>)->State decreases calls.len() {
    if calls.len()==0 {s} else {finish(apply(s,calls[0]),calls.skip(1))}
}
// Once a worker exits, legal later calls can operate on other workers only.
// A completely filled frame also takes the service out of the request loop.
pub proof fn left_loop(v:Views,s:State,calls:Seq<Call>,i:int)
    requires matched(v,s),legal(v,s,calls),0<=i<s.len(),
        s[i].stopped || r::slot(v[i],3)==r::Slot::Present(s[i].seen),
    ensures finish(s,calls)[i]==s[i],
    decreases calls.len(),
{
    if calls.len()>0 {
        let c=calls[0];assert(c.socket!=i);
        fragment(v,s,c);left_loop(v,apply(s,c),calls.skip(1),i);
    }
}
// Fold the roster byte-reader itself over all positive returns, without exposing
// future bytes on a short successful syscall or advancing on an OS error.
pub open spec fn fold(v:Views,pos:Seq<r::Cursor>,calls:Seq<Call>)->Seq<r::Cursor> decreases calls.len(){
    if calls.len()==0 {pos} else {
        let c=calls[0];
        let after=match c.result {
            Result::Data(b)=>{let q=r::Read{address:c.socket,budget:b.len()};r::next(pos,q,r::answer(v,pos,q))},
            _=>pos,
        };
        fold(v,after,calls.skip(1))
    }
}
pub proof fn interleaving(v:Views,s:State,calls:Seq<Call>)
    requires matched(v,s),legal(v,s,calls),
    ensures matched(v,finish(s,calls)),cursors(finish(s,calls))==fold(v,cursors(s),calls),
    decreases calls.len(),
{
    if calls.len()>0 {fragment(v,s,calls[0]);interleaving(v,apply(s,calls[0]),calls.skip(1));}
}

pub open spec fn local(calls:Seq<Call>,socket:nat)->Seq<u8> decreases calls.len() {
    if calls.len()==0 {seq![]}else {
        let c=calls[0];let tail=local(calls.skip(1),socket);
        match c.result {Result::Data(b)=>if c.socket==socket {b+tail}else{tail},_=>tail}
    }
}
pub open spec fn shape_trace(v:Views,s:State,calls:Seq<Call>)->bool decreases calls.len(){
    calls.len()==0 || (shaped(v,s,calls[0]) && shape_trace(v,apply(s,calls[0]),calls.skip(1)))
}
pub open spec fn stream(v:Views,s:State,calls:Seq<Call>,i:int)->bool {
    let bytes=s[i].seen+local(calls,i as nat);
    match r::slot(v[i],3) {r::Slot::Present(f)=>bytes.len()<=f.len() && bytes==f.take(bytes.len() as int),_=>false}
}
pub proof fn from_streams(v:Views,s:State,calls:Seq<Call>)
    requires matched(v,s),shape_trace(v,s,calls),
        forall|i:int|0<=i<s.len() ==> #[trigger] stream(v,s,calls,i),
    ensures legal(v,s,calls),matched(v,finish(s,calls)),cursors(finish(s,calls))==fold(v,cursors(s),calls),
    decreases calls.len(),
{
    if calls.len()>0 {
        let c=calls[0];let i=c.socket as int;let rest=calls.skip(1);let n=apply(s,c);
        assert(stream(v,s,calls,i));
        if let Result::Data(b)=c.result {
            let f=match r::slot(v[i],3){r::Slot::Present(f)=>f,_=>Seq::empty()};
            let total=s[i].seen+local(calls,c.socket);let start=s[i].seen.len() as int;
            assert(total.subrange(start,start+b.len()) =~= b);
            assert(total.subrange(start,start+b.len()) =~= f.subrange(start,start+b.len()));
        }
        fragment(v,s,c);
        assert forall|j:int|0<=j<n.len() implies #[trigger] stream(v,n,rest,j) by {
            assert(stream(v,s,calls,j));
            assert(n[j].seen+local(rest,j as nat) =~= s[j].seen+local(calls,j as nat)) by {
                if let Result::Data(b)=c.result {if j==i {assert(c.socket==j as nat);}}
            }
        }
        from_streams(v,n,rest);
    }
    interleaving(v,s,calls);
}
}
