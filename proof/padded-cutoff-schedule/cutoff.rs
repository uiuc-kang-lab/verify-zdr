//! Lift a reached fixed-width client read into the addressed public history.
use vstd::prelude::*;
use confined_boundary::{effects::{Hash,Io},noise_nk::Primitives};
use vm2_source::{registry::Exchange,socket_route::{Route,completion::{Run,Stage,vm2_socket as source}}};
use crate::{addressed::Address,delivery,ideal,joint,joint_view as j,order,public_frames as f,
    reader,routing as r,schedule as s,service,workers::Views};

verus! {
// Pending is an outstanding operation. Returned also covers a cancellation
// with zero newly consumed bytes. Neither status alone makes a public round.
pub enum Observation {Pending, Returned(Seq<u8>)}
pub struct Ticket {pub worker:Address,pub offset:nat}
pub open spec fn held(v:Views,idx:Seq<Address>,st:s::State,t:Ticket,frame:Seq<u8>)->bool {
    let i=t.worker.socket as int;
    &&& f::faithful(v,st) && i<st.c.len() && i<idx.len() && idx[i]==t.worker
    &&& st.c[i]==r::Cursor{phase:4,offset:t.offset}
    &&& r::slot(v[i],4)==r::Slot::Present(frame) && frame.len()==61474
}
pub open spec fn independent(t:Ticket,a:s::Action)->bool {
    match a {s::Action::Read(q)=>q.address!=t.worker.socket,_=>true}
}
pub proof fn while_pending<D:Hash>(v:Views,idx:Seq<Address>,st:s::State,t:Ticket,frame:Seq<u8>,b:Seq<u8>,a:s::Action)
    requires held(v,idx,st,t,frame),independent(t,a),
    ensures ({
        let next=s::advance::<D>(v,idx,st,b,a);
        &&& held(v,idx,next,t,frame) && next.seen[t.worker.socket as int]==st.seen[t.worker.socket as int]
    }),
{
    f::preserved::<D>(v,idx,st,b,a);
    if let s::Action::Read(q)=a {r::progress(v.take(st.c.len() as int),st.c,q);}
}
pub type Steps=Seq<(Seq<u8>,s::Action)>;
pub open spec fn during<D:Hash>(v:Views,idx:Seq<Address>,st:s::State,steps:Steps)->s::State
    decreases steps.len(),
{
    if steps.len()==0 {st}
    else {during::<D>(v,idx,s::advance::<D>(v,idx,st,steps[0].0,steps[0].1),steps.skip(1))}
}
pub proof fn pending_history<D:Hash>(v:Views,idx:Seq<Address>,st:s::State,t:Ticket,frame:Seq<u8>,steps:Steps)
    requires held(v,idx,st,t,frame),forall|i:int|0<=i<steps.len() ==> #[trigger] independent(t,steps[i].1),
    ensures ({
        let next=during::<D>(v,idx,st,steps);
        &&& held(v,idx,next,t,frame) && next.seen[t.worker.socket as int]==st.seen[t.worker.socket as int]
    }),
    decreases steps.len(),
{
    if steps.len()>0 {
        while_pending::<D>(v,idx,st,t,frame,steps[0].0,steps[0].1);
        assert forall|i:int|0<=i<steps.skip(1).len() implies #[trigger] independent(t,steps.skip(1)[i].1)
            by {assert(steps.skip(1)[i]==steps[i+1]);}
        pending_history::<D>(v,idx,s::advance::<D>(v,idx,st,steps[0].0,steps[0].1),t,frame,steps.skip(1));
    }
}
pub open spec fn observe<D:Hash>(v:Views,idx:Seq<Address>,st:s::State,t:Ticket,b:Seq<u8>,obs:Observation)->s::State {
    match obs {
        Observation::Pending=>st,
        Observation::Returned(bytes)=>if bytes.len()>t.offset {
            s::advance::<D>(v,idx,st,b,s::Action::Read(r::Read{address:t.worker.socket as nat,budget:(bytes.len()-t.offset) as nat}))
        } else {st},
    }
}
pub open spec fn row(t:Ticket,b:Seq<u8>,bytes:Seq<u8>)->joint::Round<s::Public> {
    let data=bytes.skip(t.offset as int);
    joint::Round{signal:b,public:s::Public::Read(r::Read{address:t.worker.socket as nat,budget:data.len()},r::Answer::Bytes(data,false)),private:seq![]}
}
pub proof fn prefix<D:Hash>(v:Views,idx:Seq<Address>,st:s::State,t:Ticket,frame:Seq<u8>,b:Seq<u8>,bytes:Seq<u8>)
    requires held(v,idx,st,t,frame),t.offset<=bytes.len()<=frame.len(),bytes==frame.take(bytes.len() as int),
    ensures ({
        let n=observe::<D>(v,idx,st,t,b,Observation::Returned(bytes));
        &&& observe::<D>(v,idx,st,t,b,Observation::Pending)==st
        &&& n.h==if bytes.len()>t.offset {st.h.push(row(t,b,bytes))}else{st.h}
        &&& n.queue==st.queue && n.pending==st.pending && f::faithful(v,n)
        &&& n.c[t.worker.socket as int]==r::Cursor{phase:4,offset:bytes.len()}
        &&& j::bytes(n.seen[t.worker.socket as int].1)==bytes
        &&& forall|i:int|0<=i<st.c.len() && i!=t.worker.socket ==> #[trigger] n.c[i]==st.c[i] && n.seen[i]==st.seen[i]
    }),
{
    let i=t.worker.socket as int;
    if bytes.len()>t.offset {
        let q=r::Read{address:t.worker.socket as nat,budget:(bytes.len()-t.offset) as nat};
        let v0=v.take(st.c.len() as int);assert(v0[i]==v[i]);
        r::resumed(v0,st.c,q,frame);r::progress(v0,st.c,q);
        assert(bytes.skip(t.offset as int) =~= frame.subrange(t.offset as int,bytes.len() as int));
        f::preserved::<D>(v,idx,st,b,s::Action::Read(q));
    }
    let n=observe::<D>(v,idx,st,t,b,Observation::Returned(bytes));
    assert(n.seen[i]==f::pair(v[i],n.c[i]));
    if bytes.len()==0 {assert(bytes =~= seq![]);}
}
pub open spec fn refused<D:Hash>(v:Views,idx:Seq<Address>,st:s::State,t:Ticket,b:Seq<u8>,p:j::Policy,input:service::Input)->bool {
    s::advance::<D>(v,idx,st,b,s::Action::Receive(t.worker,p,input))==
        s::log(st,b,s::Public::Delivery(delivery::Public::Refused(t.worker)),seq![])
}

pub open spec fn ideal_refusal<D:Hash>(idx:Seq<Address>,st:s::State,t:Ticket,p:j::Policy,input:service::Input)->bool {
    let before=(st.queue.0,ideal::project(st));
    let (after,public,private)=ideal::world::<D>(idx)(before,(),ideal::Command::Receive(t.worker,p,input),((),()));
    after==before && public==s::Public::Delivery(delivery::Public::Refused(t.worker)) && private==seq![]
}
pub proof fn phase_four_refusal<D:Hash>(v:Views,idx:Seq<Address>,st:s::State,t:Ticket,cb:Seq<u8>,p:j::Policy,input:service::Input)
    requires t.worker.socket<st.c.len(),st.c[t.worker.socket as int].phase==4,
    ensures refused::<D>(v,idx,st,t,cb,p,input) && ideal_refusal::<D>(idx,st,t,p,input),
{
    ideal::receipt::<D>(v,idx,st,cb,ideal::Command::Receive(t.worker,p,input));
}

// Calls the VM2 checked source reader, including its original frame comparison
// and authenticated writer, then relates the actual read delta to the host view.
pub fn from_reader<I:Io,J:Io,P:Primitives,D:Hash>(route:Route<I,J>,x:&mut Exchange<P>,frame:[u8;61474],
    Ghost(bindings):Ghost<Seq<vm2_source::addressed::Address>>,
    Ghost(v):Ghost<Views>,Ghost(idx):Ghost<Seq<Address>>,Ghost(st):Ghost<s::State>,Ghost(t):Ghost<Ticket>,
    Ghost(rb):Ghost<Seq<u8>>,Ghost(cb):Ghost<Seq<u8>>,Ghost(p):Ghost<j::Policy>,Ghost(input):Ghost<service::Input>)
    ->(out:Run<I,J>)
    requires old(x).valid(),held(v,idx,st,t,frame@),t.worker.socket<bindings.len(),
        bindings[t.worker.socket as int]==route.owner(),route.owner().context==t.worker.context,
        route.owner().attempt==t.worker.attempt,frame@.is_suffix_of(route.sockets().1.observed()),
    ensures ({
        let bytes=source::read_bytes(route,out);
        let n=observe::<D>(v,idx,st,t,rb,Observation::Returned(bytes));
        &&& bytes.len()<61474 ==> out.at()==Stage::ResponseReadStopped && source::record(out).is_none()
            && out.sockets().0.observed()==route.sockets().0.observed() && *final(x)==*old(x)
        &&& t.offset<=bytes.len()<61474 && bytes==frame@.take(bytes.len() as int) ==> {
            &&& n.h==if bytes.len()>t.offset {st.h.push(row(t,rb,bytes))}else{st.h}
            &&& n.queue==st.queue && n.pending==st.pending && j::bytes(n.seen[t.worker.socket as int].1)==bytes
            &&& refused::<D>(v,idx,n,t,cb,p,input) && ideal_refusal::<D>(idx,n,t,p,input)
        }
        &&& bytes==frame@ && reader::well_formed(v) ==> {
            &&& order::exact(n,t.worker.socket as nat)
            &&& refused::<D>(v,idx,n,t,cb,p,input) && ideal_refusal::<D>(idx,n,t,p,input)
            &&& s::advance::<D>(v,idx,n,cb,s::Action::Read(order::probe(t.worker.socket as nat)))==
                s::log(order::finish_cursor(n,t.worker.socket as nat),cb,
                       s::Public::Read(order::probe(t.worker.socket as nat),r::Answer::Bytes(seq![],true)),seq![])
        }
    }),
{
    let mut writer=Ghost(false);
    let out=source::receive::<I,J,P,D>(route,x,frame,std::vec![0u8;61454],std::vec![0u8;61450],&mut writer);
    proof {
        let bytes=source::read_bytes(route,out);
        let i=t.worker.socket as int;
        if t.offset<=bytes.len() && bytes==frame@.take(bytes.len() as int) {
            prefix::<D>(v,idx,st,t,frame@,rb,bytes);
            let n=observe::<D>(v,idx,st,t,rb,Observation::Returned(bytes));
            phase_four_refusal::<D>(v,idx,n,t,cb,p,input);
        }
        if bytes==frame@ && reader::well_formed(v) {
            assert(t.offset<=61474) by {
                assert(v.take(st.c.len() as int)[i]==v[i]);
                assert(r::slot(v.take(st.c.len() as int)[i],4)==r::Slot::Present(frame@));
                assert(st.c[i].offset<=frame@.len());
            }
            assert(frame@.take(61474) =~= frame@);
            prefix::<D>(v,idx,st,t,frame@,rb,bytes);
            let n=observe::<D>(v,idx,st,t,rb,Observation::Returned(bytes));
            phase_four_refusal::<D>(v,idx,n,t,cb,p,input);
            assert(n.seen[i]==f::pair(v[i],n.c[i]));
            assert(n.seen[i].1==Some(frame@));assert(v[i].traffic.is_some());
            assert(reader::framed(v[i].traffic.unwrap().1));
            assert(order::exact(n,i as nat));
            order::eof::<D>(v,idx,n,i as nat,cb,order::probe(i as nat));
        }
    }
    out
}
}
