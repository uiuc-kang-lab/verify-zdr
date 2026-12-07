//! A packet observer can also receive bytes attributed to a common public relay.
use vstd::prelude::*;
use confined_boundary::{effects::Hash,noise_nk::Primitives};
use roster::{noise,traffic,support,two};
use crate::{ordinary as o,fragments as f,raw_driver as r,raw_history as h,joint as g,demand,wire_port::Read,machine as m,hybrid,normalized,prices,mixed};
verus! {
pub open spec fn archive(h:r::Public)->Seq<u8> decreases h.len(){
    if h.len()==0{seq![]}else{let prev=archive(h.drop_last());match h.last().1 {
        r::Visible::Physical(_,_,_,r::Returned::Bytes(b))=>prev+b,_=>prev}}
}
pub struct Claim {
    pub route:f::Binding,pub demand:usize,pub offered:Seq<f::Part>,pub accepted:usize,pub result:r::Geometry,
}
pub enum Supply {Packet,Public(Claim)}
#[verifier::reject_recursive_types(G)]
pub struct Relay<G>{pub decide:spec_fn(r::Public,Read,usize,G)->Supply,pub effort:spec_fn(r::Public,Read,usize,G)->mixed::Trace}
pub struct Lane {pub route:f::Binding,pub cut:usize,pub queued:Seq<u8>,pub failed:bool}
pub struct State<B,C,G>{pub packet:o::State<B,C,G>,pub ports:Seq<Lane>,pub work:mixed::Trace}
pub open spec fn initial<B,C,G>(s:o::State<B,C,G>,bindings:Seq<f::Binding>)->State<B,C,G>{
    State{packet:s,ports:bindings.map(|i:int,b:f::Binding|Lane{route:b,cut:s.lanes[i].ticket.offset,queued:seq![],failed:false}),work:seq![]}
}
pub open spec fn public(s:h::Full)->r::Public {r::public(g::host_history(s))}
pub open spec fn fill(history:r::Public,l:Lane,c:Claim)->Seq<u8>{
    l.queued+f::selected(archive(history),c.offered).take(c.accepted as int)
}
pub open spec fn offered(history:r::Public,l:Lane,c:Claim)->bool {
    l.route==c.route && c.demand>0 && f::defined(archive(history),c.offered) && c.accepted<=c.offered.len()
}
pub open spec fn data(history:r::Public,l:Lane,k:Read,c:Claim)->Option<h::Physical>{
    if !offered(history,l,c){None}else{
    let q=fill(history,l,c);let kind=match c.result{
        r::Geometry::Bytes(n)=>if n==0 || n>c.demand || n>q.len() || l.cut+n>usize::MAX{None}else{
            match r::vector(q.take(n as int)){Some(b)=>Some(demand::RawRow::Bytes(b)),None=>None}},
        r::Geometry::Interrupted=>Some(demand::RawRow::Interrupted),
        r::Geometry::Failed=>Some(demand::RawRow::Failed),
        r::Geometry::Eof=>if q.len()==0{Some(demand::RawRow::Eof)}else{None},
    };
    match kind{Some(returned)=>Some(h::Physical{ticket:k,cut:l.cut,demand:c.demand,returned}),None=>None}}
}
pub open spec fn aligned<P:Primitives,B,C,G>(p:o::Setup<P,B,C,G>,s:State<B,C,G>,k:Read)->bool{
    let j=k.socket as int; f::distinct(s.ports.map(|_,l:Lane|l.route)) && j<s.ports.len() && j<s.packet.lanes.len() && s.packet.lanes[j].ticket==k
        && j<p.src.base.idx.len() && s.ports[j].route.recipient.address==p.src.base.idx[j]
        && s.ports[j].route.recipient.address.socket==k.socket && 1<=k.phase<=4
        && s.ports[j].route.recipient.to_service==(k.phase==1 || k.phase==3)
}
pub open spec fn matched<B,C,G>(s:State<B,C,G>,k:Read,row:h::Physical)->bool{
    let j=k.socket as int;let lane=s.packet.lanes[j];let l=s.ports[j];let key=(k.socket as nat,k.phase);
    let frame=s.packet.bank[key].unwrap();
    if row.returned is Interrupted {!l.failed && !lane.closed}else{
    !l.failed && !lane.closed && s.packet.bank.contains_key(key) && s.packet.bank[key].is_some() &&
        k.offset+lane.have==l.cut && l.cut<=frame.len() && lane.have<=k.budget &&
        row.demand==r::cap(k,frame)-lane.have &&
        match row.returned{
            demand::RawRow::Bytes(b)=>b.len()>0 && l.cut+b.len()<=frame.len() && lane.have+b.len()<=k.budget
                && b@==frame.subrange(l.cut as int,l.cut as int+b.len()),
            demand::RawRow::Interrupted=>true,_=>false}}
}
pub open spec fn issue<B,C,G>(s:State<B,C,G>,k:Read,signal:g::Bytes,c:Claim,row:h::Physical)->State<B,C,G>{
    let t=s.packet;let j=k.socket as int;let l=s.ports[j];let logical=t.lanes[j];let n=h::width(row);
    let good=matched(s,k,row);let q=fill(public(t.history),l,c);
    let port=Lane{cut:(l.cut+n) as usize,queued:q.skip(n as int),failed:!good,..l};
    let target=r::Lane{have:if good{(logical.have+n) as usize}else{logical.have},closed:logical.closed || !good,..logical};
    let u=t.src;let app=crate::interleaved::State{tape:u.app.tape.skip(1),..u.app};
    let next=o::State{src:crate::dynamic::State{app,..u},history:t.history.push(h::row(signal,row)),
        lanes:t.lanes.update(j,target),tape:t.tape.skip(1),..t};
    State{packet:next,ports:s.ports.update(j,port),work:s.work+h::copies(row)}
}
pub open spec fn idle<B,C,G>(s:State<B,C,G>,cost:mixed::Trace)->State<B,C,G>{
    let t=s.packet;let u=t.src;let app=crate::interleaved::State{tape:u.app.tape.skip(1),..u.app};
    State{packet:o::State{src:crate::dynamic::State{app,..u},tape:t.tape.skip(1),..t},work:s.work+cost,..s}
}
pub open spec fn invalid<B,C,G>(s:State<B,C,G>)->State<B,C,G>{State{packet:o::State{problem:Some(r::Problem::Geometry),..s.packet},..s}}
pub open spec fn original<D:Hash,P:Primitives,B,C,G>(p:o::Setup<P,B,C,G>,s:State<B,C,G>,event:m::Event)->State<B,C,G>{
    let t=o::take::<D,_,_,_,_>(p,s.packet,event);
    let ports=if t.history.len()==s.packet.history.len()+1 && t.history.last().public is Physical{
        let v=t.history.last().public->Physical_0;let i=v.ticket.socket as int;
        if i<s.ports.len(){let l=s.ports[i];s.ports.update(i,Lane{cut:(v.cut+h::width(v)) as usize,..l})}else{s.ports}
    }else{s.ports};
    State{packet:t,ports,..s}
}
pub open spec fn take<D:Hash,P:Primitives,B,C,G>(p:o::Setup<P,B,C,G>,relay:Relay<G>,s:State<B,C,G>,e:m::Event)->State<B,C,G>{
    let t=s.packet;match o::choice(p,t){
        None=>s,Some((_,signal,h::Choice::Receive(k)))=>{
            if !aligned(p,s,k) || !(e is Local){invalid(s)}else{
                let history=public(t.history);let l=s.ports[k.socket as int];
                match (relay.decide)(history,k,l.cut,t.tape[0].geometry){
                    Supply::Packet=>if l.failed || l.queued.len()>0{invalid(s)}else{original::<D,_,_,_,_>(p,s,e)},
                    Supply::Public(c)=>match data(history,l,k,c){None=>invalid(s),Some(v)=>issue(s,k,signal,c,v)},
                }
            }
        },
        Some((_,_,h::Choice::Finish(k))) if k.socket<s.ports.len() && s.ports[k.socket as int].failed=>{
            if aligned(p,s,k) && e is Local{idle(s,h::turn(r::lift(p.observer),t.history).1)}else{invalid(s)}
        },
        _=>original::<D,_,_,_,_>(p,s,e),
    }
}
pub open spec fn account<P:Primitives,B,C,G>(p:o::Setup<P,B,C,G>,z:Relay<G>,s:State<B,C,G>,e:m::Event,next:State<B,C,G>)->State<B,C,G>{
    match o::choice(p,s.packet){
        Some((_,_,h::Choice::Receive(k))) if aligned(p,s,k) && e is Local=>{
            let w=(z.effort)(public(s.packet.history),k,s.ports[k.socket as int].cut,s.packet.tape[0].geometry);
            State{work:next.work+w,..next}
        },_=>next,
    }
}
pub proof fn wrong_route(hist:r::Public,l:Lane,k:Read,c:Claim)
    requires l.route!=c.route,ensures data(hist,l,k,c).is_none(),
{}
pub open spec fn driver<D:Hash,P:Primitives,B,C,G>(p:o::Setup<P,B,C,G>,relay:Relay<G>)->m::Driver<State<B,C,G>>{
    m::Driver{choose:|s:State<B,C,G>|o::command(p,s.packet),receive:|s,e|account(p,relay,s,e,take::<D,_,_,_,_>(p,relay,s,e)),
        vote:|s:State<B,C,G>|o::vote(p,s.packet)}
}
pub proof fn packet_fee<N:noise::Primitives,D:Hash,P:Primitives,B,C,G>(workers:hybrid::Roster,p:o::Setup<P,B,C,G>,relay:Relay<G>,s:State<B,C,G>,fuel:nat,d:nat,caps:Seq<nat>)
    requires d>0,two::scale()>0,hybrid::valid::<N,_>(workers,seq![],driver::<D,_,_,_,_>(p,relay),s,fuel),
        normalized::priced::<N,_>(workers,seq![],driver::<D,_,_,_,_>(p,relay),s,fuel,d,caps),
    ensures ({let z=driver::<D,_,_,_,_>(p,relay);
        d*traffic::dist(hybrid::score::<N,_>(workers,seq![],z,s,fuel,true),hybrid::score::<N,_>(workers,seq![],z,s,fuel,false))
            <=support::mass(hybrid::laws(workers))*prices::total(caps)}),
{normalized::comparison::<N,_>(workers,driver::<D,_,_,_,_>(p,relay),s,fuel,d,caps);}
}
