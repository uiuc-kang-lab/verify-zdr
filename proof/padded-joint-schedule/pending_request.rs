//! A pending service read owns a socket and offset while other actors continue.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{addressed::Address,joint_view as j,public_frames as f,routing as r,schedule as s,workers::Views};
verus! {
pub struct Ticket {pub address:nat,pub offset:nat,pub capacity:nat}
pub enum Status {Positive(nat),Interrupted,Eof,Error}
pub open spec fn begin(c:Seq<r::Cursor>,address:nat,width:nat)->Option<Ticket> {
    let i=address as int;
    if i<c.len() && c[i].phase==3 && c[i].offset<width {
        Some(Ticket{address,offset:c[i].offset,capacity:(width-c[i].offset) as nat})
    } else {None}
}
pub open spec fn held(st:s::State,t:Ticket)->bool {
    t.address<st.c.len() && st.c[t.address as int]==r::Cursor{phase:3,offset:t.offset} && t.capacity>0
}
pub proof fn acquired(st:s::State,address:nat,width:nat)
    requires begin(st.c,address,width).is_some(),
    ensures ({let t=begin(st.c,address,width).unwrap();
        held(st,t) && t.address==address && t.offset+t.capacity==width}),
{}
pub open spec fn independent(t:Ticket,a:s::Action)->bool {
    match a {s::Action::Read(q)=>q.address!=t.address,_=>true}
}
pub proof fn other_action<D:Hash>(v:Views,idx:Seq<Address>,st:s::State,t:Ticket,b:Seq<u8>,a:s::Action)
    requires held(st,t),f::faithful(v,st),independent(t,a),
    ensures ({let next=s::advance::<D>(v,idx,st,b,a);held(next,t) && f::faithful(v,next)
        && next.seen[t.address as int]==st.seen[t.address as int]}),
{
    f::preserved::<D>(v,idx,st,b,a);
    if let s::Action::Read(q)=a {r::progress(v.take(st.c.len() as int),st.c,q);}
}
pub type Actions=Seq<(Seq<u8>,s::Action)>;
pub open spec fn drain<D:Hash>(v:Views,idx:Seq<Address>,st:s::State,a:Actions)->s::State decreases a.len(){
    if a.len()==0 {st}else{drain::<D>(v,idx,s::advance::<D>(v,idx,st,a[0].0,a[0].1),a.skip(1))}
}
pub proof fn waiting<D:Hash>(v:Views,idx:Seq<Address>,st:s::State,t:Ticket,a:Actions)
    requires held(st,t),f::faithful(v,st),forall|i:int|0<=i<a.len() ==> #[trigger] independent(t,a[i].1),
    ensures ({let n=drain::<D>(v,idx,st,a);held(n,t) && f::faithful(v,n) && n.seen[t.address as int]==st.seen[t.address as int]}),
    decreases a.len(),
{
    if a.len()>0 {
        other_action::<D>(v,idx,st,t,a[0].0,a[0].1);
        assert forall|i:int|0<=i<a.skip(1).len() implies #[trigger] independent(t,a.skip(1)[i].1) by {assert(a.skip(1)[i]==a[i+1]);}
        waiting::<D>(v,idx,s::advance::<D>(v,idx,st,a[0].0,a[0].1),t,a.skip(1));
    }
}
// Return metadata is separate from begin. The positive count arrives on the
// transfer observation. Status-only returns have no newly received bytes.
pub open spec fn resume<D:Hash>(v:Views,idx:Seq<Address>,st:s::State,t:Ticket,b:Seq<u8>,status:Status)->s::State{
    match status{
        Status::Positive(n)=>s::advance::<D>(v,idx,st,b,s::Action::Read(r::Read{address:t.address,budget:n})),
        _=>st,
    }
}
pub proof fn returned<D:Hash>(v:Views,idx:Seq<Address>,st:s::State,t:Ticket,b:Seq<u8>,status:Status,frame:Seq<u8>)
    requires held(st,t),f::faithful(v,st),r::slot(v[t.address as int],3)==r::Slot::Present(frame),
        frame.len()==t.offset+t.capacity,status matches Status::Positive(n) ==> 0<n<=t.capacity,
    ensures ({
        let next=resume::<D>(v,idx,st,t,b,status);let i=t.address as int;
        match status{
            Status::Positive(n)=>{
                let q=r::Read{address:t.address,budget:n};let bytes=frame.subrange(t.offset as int,(t.offset+n) as int);
                &&& next.h==st.h.push(crate::joint::Round{signal:b,public:s::Public::Read(q,r::Answer::Bytes(bytes,false)),private:seq![]})
                &&& next.c[i]==r::Cursor{phase:3,offset:t.offset+n}
                &&& next.seen[i].0==Some(j::bytes(st.seen[i].0)+bytes) && next.queue==st.queue
            },
            _=>next==st,
        }
    }),
{
    if let Status::Positive(n)=status{
        let view=v.take(st.c.len() as int);let q=r::Read{address:t.address,budget:n};
        assert(view[t.address as int]==v[t.address as int]);r::resumed(view,st.c,q,frame);
    }
}

pub open spec fn observed(c:crate::fragments::Call)->Status {
    match c.result {crate::fragments::Result::Data(b)=>Status::Positive(b.len()),
        crate::fragments::Result::Interrupted=>Status::Interrupted,crate::fragments::Result::Eof=>Status::Eof,
        crate::fragments::Result::Failed=>Status::Error}
}
// The pending ticket carries no bytes. Get the return size from the call
// metadata and identify its bytes from the authenticated stream relation.
pub proof fn source<D:Hash>(v:Views,idx:Seq<Address>,st:s::State,t:Ticket,others:Actions,signal:Seq<u8>,
    sockets:crate::fragments::State,calls:Seq<crate::fragments::Call>)
    requires held(st,t),f::faithful(v,st),
        forall|j:int|0<=j<others.len() ==> #[trigger] independent(t,others[j].1),
        crate::fragments::matched(v,sockets),crate::fragments::shape_trace(v,sockets,calls),
        forall|j:int|0<=j<sockets.len() ==> #[trigger] crate::fragments::stream(v,sockets,calls,j),
        calls.len()>0,calls[0].socket==t.address,calls[0].capacity==t.capacity,
        sockets[t.address as int].seen.len()==t.offset,
    ensures ({
        let ready=drain::<D>(v,idx,st,others);let c=calls[0];
        let next=resume::<D>(v,idx,ready,t,signal,observed(c));
        match c.result {
            crate::fragments::Result::Data(b)=>{
                let q=r::Read{address:t.address,budget:b.len()};
                &&& next.h==ready.h.push(crate::joint::Round{signal,public:s::Public::Read(q,r::Answer::Bytes(b,false)),private:seq![]})
                &&& next.c[t.address as int].offset==t.offset+b.len()
                &&& next.queue==ready.queue
            },_=>next==ready,
        }
    }),
{
    crate::fragments::from_streams(v,sockets,calls);
    waiting::<D>(v,idx,st,t,others);let ready=drain::<D>(v,idx,st,others);
    let frame=match r::slot(v[t.address as int],3){r::Slot::Present(f)=>f,_=>Seq::empty()};
    returned::<D>(v,idx,ready,t,signal,observed(calls[0]),frame);
}
}
