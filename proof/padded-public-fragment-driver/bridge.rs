//! Compare the public packet branch with an actual received byte batch.
use vstd::prelude::*;
use confined_boundary::{effects::Hash,noise_nk::Primitives,stream::Raw};
use crate::{continued,fragments as f,multiplexed_session_relay as fifo,public_fragments as b,
    raw_driver as r,raw_history as h,raw_experiment as x,ordinary as o,machine as m,demand as d,
    wire_port::Read};
verus! {
pub open spec fn pending(t:Seq<fifo::Byte>,l:b::Lane)->Seq<u8>{
    let id=l.route.connection;let dir=l.route.recipient.to_service;
    fifo::writes(t,id,dir).skip(fifo::reads(t,id,dir).len() as int)
}
pub open spec fn origin(t:Seq<fifo::Byte>,start:int,bytes:Seq<u8>,i:int,labels:Map<int,f::Source>)->bool{
    exists|w:int|#[trigger] fifo::origin(t,start+i,w) && f::label(t,w,labels[w]) && t[w].value==bytes[i]
}
pub proof fn fifo_payload(history:r::Public,l:b::Lane,k:Read,c:b::Claim,old:Seq<fifo::Byte>,written:Seq<fifo::Byte>,seen:Seq<fifo::Byte>,
    actual:Vec<u8>,indices:Seq<int>,labels:Map<int,f::Source>)
    requires b::offered(history,l,c),c.result==r::Geometry::Bytes(actual.len()),0<actual.len()<=c.demand,
        l.cut+actual.len()<=usize::MAX,f::disclosed(old,indices,b::archive(history)),f::annotations(old,labels),fifo::legal(seen),
        l.queued==pending(old,l),
        fifo::batch(old,written,l.route.connection,l.route.recipient.to_service,true,
            f::selected(b::archive(history),c.offered).take(c.accepted as int)),
        fifo::batch(written,seen,l.route.connection,l.route.recipient.to_service,false,actual@),
    ensures b::data(history,l,k,c).is_some(),
        b::data(history,l,k,c).unwrap().returned matches d::RawRow::Bytes(buffer) && buffer@==actual@,
        b::data(history,l,k,c).unwrap().cut==l.cut,b::data(history,l,k,c).unwrap().demand==c.demand,b::data(history,l,k,c).unwrap().ticket==k,
        pending(seen,l)==b::fill(history,l,c).skip(actual.len() as int),
        forall|i:int|0<=i<actual.len() ==> origin(seen,written.len() as int,actual@,i,f::record(labels,old.len(),c.accepted as nat,indices,c.offered)),
{
    let id=l.route.connection;let dir=l.route.recipient.to_service;
    let a=b::archive(history);let bytes=f::selected(a,c.offered).take(c.accepted as int);
    let w0=fifo::writes(old,id,dir);let r0=fifo::reads(old,id,dir);
    fifo::batch_projection(old,written,id,dir,true,bytes,id,dir,true);
    fifo::batch_projection(old,written,id,dir,true,bytes,id,dir,false);
    fifo::batch_projection(written,seen,id,dir,false,actual@,id,dir,true);
    fifo::batch_projection(written,seen,id,dir,false,actual@,id,dir,false);
    fifo::prefix_history(seen,written.len() as int,id,dir,true);
    fifo::prefix_history(written,old.len() as int,id,dir,true);
    fifo::directional(old,id,dir);fifo::directional(seen,id,dir);
    let q=b::fill(history,l,c);
    assert(q =~= (w0+bytes).skip(r0.len() as int));
    assert(actual.len()<=q.len());
    assert(q.take(actual.len() as int) =~= actual@);
    assert(exists|v:Vec<u8>|v@==q.take(actual.len() as int));
    assert(pending(seen,l) =~= q.skip(actual.len() as int));
    let out=b::data(history,l,k,c);assert(out.is_some());assert(out.unwrap().returned matches d::RawRow::Bytes(buffer) && buffer@==actual@);
    let p=|_:f::Archive|c.offered;f::written(written,old,l.route,indices,a,p,c.accepted as nat,labels);
    let log=f::record(labels,old.len(),c.accepted as nat,indices,c.offered);f::read_labels(seen,written,l.route,actual@,log);
    assert forall|i:int|0<=i<actual.len() implies #[trigger] origin(seen,written.len() as int,actual@,i,log) by{
        f::annotated_byte(seen,written,l.route,actual@,i,log);
        let w=choose|w:int|#[trigger] fifo::origin(seen,written.len()+i,w) && seen[w].value==actual@[i];
        assert(f::label(seen,w,log[w]));
    }
}
pub open spec fn active<P:Primitives,B,C,G>(p:o::Setup<P,B,C,G>,z:b::Relay<G>,s:b::State<B,C,G>,k:Read,signal:Seq<u8>,c:b::Claim)->bool{
    &&& o::choice(p,s.packet) matches Some((_,sg,h::Choice::Receive(asked))) && sg==signal && asked==k
    &&& b::aligned(p,s,k)
    &&& (z.decide)(b::public(s.packet.history),k,s.ports[k.socket as int].cut,s.packet.tape[0].geometry)==b::Supply::Public(c)
    &&& b::data(b::public(s.packet.history),s.ports[k.socket as int],k,c).is_some()
}
pub proof fn received<D:Hash,P:Primitives,B,C,G>(p:o::Setup<P,B,C,G>,z:b::Relay<G>,s:b::State<B,C,G>,k:Read,signal:Seq<u8>,c:b::Claim)
    requires active(p,z,s,k,signal,c),
    ensures ({
        let j=k.socket as int;let l=s.ports[j];let t=b::take::<D,_,_,_,_>(p,z,s,m::Event::Local);
        let v=b::data(b::public(s.packet.history),l,k,c).unwrap();
        &&& t.packet.history==s.packet.history.push(h::row(signal,v)) && t.packet.problem==s.packet.problem
        &&& t.packet.src.app.app==s.packet.src.app.app && t.packet.src.app.actor==s.packet.src.app.actor && t.packet.src.log==s.packet.src.log
        &&& t.ports[j].route==l.route && t.ports[j].failed==!b::matched(s,k,v)
        &&& t.ports[j].cut as int==l.cut+h::width(v) && t.work==s.work+h::copies(v)
        &&& forall|i:int|0<=i<t.ports.len() && i!=j ==> #[trigger] t.ports[i]==s.ports[i]
    }),
{}
pub proof fn retired<D:Hash,P:Primitives,B,C,G>(p:o::Setup<P,B,C,G>,z:b::Relay<G>,s:b::State<B,C,G>,k:Read)
    requires o::choice(p,s.packet) matches Some((_,_,h::Choice::Finish(a))) && a==k,b::aligned(p,s,k),s.ports[k.socket as int].failed,
    ensures ({
        let t=b::take::<D,_,_,_,_>(p,z,s,m::Event::Local);
        &&& t.packet.history==s.packet.history && t.packet.src.app.app==s.packet.src.app.app && t.packet.src.app.actor==s.packet.src.app.actor
        &&& t.ports==s.ports && t.packet.problem==s.packet.problem && t.packet.tape==s.packet.tape.skip(1)
    }),
{}
}
