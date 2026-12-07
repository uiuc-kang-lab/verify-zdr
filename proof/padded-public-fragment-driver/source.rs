//! External receiver returns are consumed only after the public controller's choice.
use vstd::prelude::*;
use confined_boundary::{effects::Hash,noise_nk::Primitives};
use crate::{continued,raw_history as h,raw_driver as r,wire_port::Read,demand as d,
    machine as m,ordinary as o,public_fragments as b,public_fragment_source as join,multiplexed_session_relay as fifo,fragments as f};
verus! {
pub struct Return {pub tag:continued::Tagged,pub remaining:Seq<u8>}
#[verifier::reject_recursive_types(G)]
pub struct Source<G>{pub returned:spec_fn(r::Public,Read,usize,G)->Option<Return>,pub unresolved_vote:bool}
pub open spec fn shape(l:b::Lane,k:Read,t:Return)->bool{
    let v=t.tag.public;
    t.tag.route==l.route && v.ticket==k && v.cut==l.cut && v.demand>0 &&
        match v.returned {d::RawRow::Bytes(a)=>0<a.len()<=v.demand && v.cut+a.len()<=usize::MAX,
            d::RawRow::Eof=>t.remaining.len()==0,_=>true}
}
pub open spec fn canonical(v:h::Physical)->h::Physical{
    match v.returned{d::RawRow::Bytes(a)=>h::Physical{returned:d::RawRow::Bytes(r::vector(a@).unwrap()),..v},_=>v}
}
pub open spec fn native<D:Hash,P:Primitives,B,C,G>(p:o::Setup<P,B,C,G>,relay:b::Relay<G>,src:Source<G>,s:b::State<B,C,G>,e:m::Event)->b::State<B,C,G>{
    let t=s.packet;match o::choice(p,t){
        Some((_,signal,h::Choice::Receive(k))) if b::aligned(p,s,k) && e is Local=>{
            let i=k.socket as int;let l=s.ports[i];let hist=b::public(t.history);
            match (relay.decide)(hist,k,l.cut,t.tape[0].geometry){
                b::Supply::Public(c)=>match (src.returned)(hist,k,l.cut,t.tape[0].geometry){
                    Some(a) if shape(l,k,a)=>{
                        let next=b::issue(s,k,signal,c,canonical(a.tag.public));
                        b::State{ports:next.ports.update(i,b::Lane{queued:a.remaining,..next.ports[i]}),..next}
                    },_=>b::invalid(s)
                },_=>b::take::<D,_,_,_,_>(p,relay,s,e)
            }
        },_=>b::take::<D,_,_,_,_>(p,relay,s,e)
    }
}
pub open spec fn driver<D:Hash,P:Primitives,B,C,G>(p:o::Setup<P,B,C,G>,relay:b::Relay<G>,src:Source<G>)->m::Driver<b::State<B,C,G>>{
    m::Driver{choose:b::driver::<D,_,_,_,_>(p,relay).choose,receive:|s,e|b::account(p,relay,s,e,native::<D,_,_,_,_>(p,relay,src,s,e)),
        vote:|s:b::State<B,C,G>|if s.packet.problem.is_some(){src.unresolved_vote}else{o::vote(p,s.packet)}}
}
pub proof fn canonical_bytes(v:h::Physical)
    ensures r::event(h::Event::Physical(canonical(v)))==r::event(h::Event::Physical(v)), h::width(canonical(v))==h::width(v),
{if let d::RawRow::Bytes(a)=v.returned {assert(exists|b:Vec<u8>|b@==a@);}}
pub proof fn same_call<D:Hash,P:Primitives,B,C,G>(p:o::Setup<P,B,C,G>,z:b::Relay<G>,src:Source<G>,s:b::State<B,C,G>,k:Read,signal:Seq<u8>,c:b::Claim,a:Return)
    requires join::active(p,z,s,k,signal,c),shape(s.ports[k.socket as int],k,a),
        (src.returned)(b::public(s.packet.history),k,a.tag.public.cut,s.packet.tape[0].geometry)==Some(a),
        canonical(a.tag.public)==b::data(b::public(s.packet.history),s.ports[k.socket as int],k,c).unwrap(),
        a.remaining==b::fill(b::public(s.packet.history),s.ports[k.socket as int],c).skip(h::width(a.tag.public) as int),
    ensures native::<D,_,_,_,_>(p,z,src,s,m::Event::Local)==b::take::<D,_,_,_,_>(p,z,s,m::Event::Local),
{
    let i=k.socket as int;let next=b::take::<D,_,_,_,_>(p,z,s,m::Event::Local);
    canonical_bytes(a.tag.public);
    assert(next.ports.update(i,b::Lane{queued:a.remaining,..next.ports[i]}) =~= next.ports);
}

pub struct Journal {pub before:Seq<fifo::Byte>,pub written:Seq<fifo::Byte>,pub seen:Seq<fifo::Byte>,pub disclosed:Seq<int>,pub labels:Map<int,f::Source>}
pub open spec fn recorded(history:r::Public,l:b::Lane,k:Read,c:b::Claim,a:Return,j:Journal)->bool{
    let b=a.tag.public.returned->Bytes_0;let route=l.route;
    &&& shape(l,k,a) && a.tag.public.returned is Bytes && a.tag.public.demand==c.demand
    &&& b::offered(history,l,c) && c.result==r::Geometry::Bytes(b.len())
    &&& f::disclosed(j.before,j.disclosed,b::archive(history)) && f::annotations(j.before,j.labels) && fifo::legal(j.seen)
    &&& l.queued==join::pending(j.before,l) && a.remaining==join::pending(j.seen,l)
    &&& fifo::batch(j.before,j.written,route.connection,route.recipient.to_service,true,
        f::selected(b::archive(history),c.offered).take(c.accepted as int))
    &&& fifo::batch(j.written,j.seen,route.connection,route.recipient.to_service,false,b@)
}
pub proof fn witnessed<D:Hash,P:Primitives,B,C,G>(p:o::Setup<P,B,C,G>,z:b::Relay<G>,src:Source<G>,s:b::State<B,C,G>,k:Read,
    signal:Seq<u8>,c:b::Claim,a:Return,j:Journal)
    requires b::aligned(p,s,k),o::choice(p,s.packet) matches Some((_,sg,h::Choice::Receive(asked))) && sg==signal && asked==k,
        (z.decide)(b::public(s.packet.history),k,a.tag.public.cut,s.packet.tape[0].geometry)==b::Supply::Public(c),
        (src.returned)(b::public(s.packet.history),k,a.tag.public.cut,s.packet.tape[0].geometry)==Some(a),
        recorded(b::public(s.packet.history),s.ports[k.socket as int],k,c,a,j),
    ensures native::<D,_,_,_,_>(p,z,src,s,m::Event::Local)==b::take::<D,_,_,_,_>(p,z,s,m::Event::Local),
        b::take::<D,_,_,_,_>(p,z,s,m::Event::Local).packet.problem==s.packet.problem,
{
    let l=s.ports[k.socket as int];let hist=b::public(s.packet.history);let actual=a.tag.public.returned->Bytes_0;
    join::fifo_payload(hist,l,k,c,j.before,j.written,j.seen,actual,j.disclosed,j.labels);
    let v=b::data(hist,l,k,c).unwrap();let expected=b::fill(hist,l,c).take(actual.len() as int);
    assert(expected==actual@);assert(canonical(a.tag.public)==v);
    same_call::<D,_,_,_,_>(p,z,src,s,k,signal,c,a);join::received::<D,_,_,_,_>(p,z,s,k,signal,c);
}

// A certified positive report retains the public bytes in both native rich-history paths.
pub proof fn first_return<S:confined_boundary::stream::Raw,T,K,B,C>(p:crate::raw_experiment::Runtime<T,K,B,C>,
    st:crate::raw_experiment::State<S,T,B>,tick:crate::raw_experiment::Tick<S,K,C>,a:Return)
    requires tick.observed==crate::raw_source::observation(a.tag.public),
        h::physical(p.observer,st.history,st.lanes,tick.after,tick.observed).is_some(),
        crate::wire_port::query((p.memory)(st.core),crate::pending::query(a.tag.public.ticket))==Some(a.tag.public.ticket),
    ensures ({let out=crate::raw_experiment::step(p,st,tick);let t=out.unwrap();
        &&& out.is_some() && t.history.last().private.len()==0 && t.core==st.core && t.actor==st.actor
        &&& r::event(t.history.last().public)==r::event(h::Event::Physical(canonical(a.tag.public)))
    }),
{
    canonical_bytes(a.tag.public);h::reached(p.observer,st.history,st.lanes,tick.after,tick.observed,p.config);
}
pub proof fn later_return<S:confined_boundary::stream::Raw,T,B>(z:h::Observer,st:crate::raw_experiment::State<S,T,B>,l:b::Lane,
    base:nat,a:Return,j:Journal,hist:r::Public,k:Read,c:b::Claim)
    requires recorded(hist,l,k,c,a,j),h::turn(z,st.history).0 matches Some((_,_,h::Choice::Receive(asked))) && asked==k,
        l.route.recipient.address.socket==k.socket,k.socket<st.lanes.len(),st.lanes[k.socket as int].key()==k,st.lanes[k.socket as int].failed(),
        base+l.cut==fifo::reads(j.written,l.route.connection,l.route.recipient.to_service).len(),
    ensures ({let out=continued::observe(z,st,l.route,base,j.written,j.seen,a.tag);let t=out.unwrap();
        &&& out.is_some() && t.history.last().private.len()==0 && t.core==st.core && t.actor==st.actor && t.lanes==st.lanes
        &&& r::event(t.history.last().public)==r::event(h::Event::Physical(canonical(a.tag.public)))
    }),
{canonical_bytes(a.tag.public);}
pub open spec fn status(hist:r::Public,l:b::Lane,k:Read,c:b::Claim,a:Return)->bool{
    b::offered(hist,l,c) && shape(l,k,a) && a.tag.public.demand==c.demand && a.remaining==b::fill(hist,l,c) &&
        match (c.result,a.tag.public.returned){
            (r::Geometry::Interrupted,d::RawRow::Interrupted)|(r::Geometry::Failed,d::RawRow::Failed)=>true,
            (r::Geometry::Eof,d::RawRow::Eof)=>a.remaining.len()==0,_=>false}
}
pub open spec fn supported<P:Primitives,B,C,G>(p:o::Setup<P,B,C,G>,z:b::Relay<G>,src:Source<G>,s:b::State<B,C,G>)->bool{
    match o::choice(p,s.packet){
        Some((_,_,h::Choice::Receive(k))) if b::aligned(p,s,k)=>{
            let hist=b::public(s.packet.history);let l=s.ports[k.socket as int];let coin=s.packet.tape[0].geometry;
            match (z.decide)(hist,k,l.cut,coin){
                b::Supply::Public(c)=>match (src.returned)(hist,k,l.cut,coin){
                    Some(a)=>status(hist,l,k,c,a) || exists|j:Journal|#[trigger] recorded(hist,l,k,c,a,j),None=>false},
                _=>true}
        },_=>true}
}
pub proof fn one<D:Hash,P:Primitives,B,C,G>(p:o::Setup<P,B,C,G>,z:b::Relay<G>,src:Source<G>,s:b::State<B,C,G>,e:m::Event)
    requires supported(p,z,src,s),
    ensures native::<D,_,_,_,_>(p,z,src,s,e)==b::take::<D,_,_,_,_>(p,z,s,e),
{
    if let Some((_,signal,h::Choice::Receive(k)))=o::choice(p,s.packet){
        if b::aligned(p,s,k) && e is Local{
            let hist=b::public(s.packet.history);let l=s.ports[k.socket as int];let coin=s.packet.tape[0].geometry;
            if let b::Supply::Public(c)=(z.decide)(hist,k,l.cut,coin){
                let a=(src.returned)(hist,k,l.cut,coin).unwrap();
                if status(hist,l,k,c,a){assert(h::width(a.tag.public)==0);assert(a.remaining.skip(0) =~= a.remaining);
                    same_call::<D,_,_,_,_>(p,z,src,s,k,signal,c,a);
                }else{
                    let j=choose|j:Journal|recorded(hist,l,k,c,a,j);witnessed::<D,_,_,_,_>(p,z,src,s,k,signal,c,a,j);
                }
            }
        }
    }
}
pub open spec fn covered<D:Hash,P:Primitives,B,C,G>(cs:Seq<m::Channel>,p:o::Setup<P,B,C,G>,z:b::Relay<G>,src:Source<G>,s:m::State<b::State<B,C,G>>,fuel:nat)->bool
    decreases fuel,{
    let packet=b::driver::<D,_,_,_,_>(p,z);
    if fuel==0 || (packet.choose)(s.local).is_none(){s.local.packet.problem.is_none()}else{
        supported(p,z,src,s.local) && covered::<D,_,_,_,_>(cs,p,z,src,m::step(cs,packet,s,(packet.choose)(s.local).unwrap()),(fuel-1) as nat)}
}
pub proof fn whole<D:Hash,P:Primitives,B,C,G>(cs:Seq<m::Channel>,p:o::Setup<P,B,C,G>,z:b::Relay<G>,src:Source<G>,s:m::State<b::State<B,C,G>>,fuel:nat)
    requires covered::<D,_,_,_,_>(cs,p,z,src,s,fuel),
    ensures ({let packet=b::driver::<D,_,_,_,_>(p,z);let observed=driver::<D,_,_,_,_>(p,z,src);
        let end=m::run(cs,packet,s,fuel);
        &&& end==m::run(cs,observed,s,fuel) && end.packet.problem.is_none() && (observed.vote)(end)==(packet.vote)(end)
    }),decreases fuel,
{
    let packet=b::driver::<D,_,_,_,_>(p,z);let observed=driver::<D,_,_,_,_>(p,z,src);
    if fuel>0 {if let Some(cmd)=(packet.choose)(s.local){
        assert forall|e:m::Event| #[trigger] (observed.receive)(s.local,e)==(packet.receive)(s.local,e) by{
            one::<D,_,_,_,_>(p,z,src,s.local,e);
        }
        let next=m::step(cs,packet,s,cmd);assert(next==m::step(cs,observed,s,cmd));whole::<D,_,_,_,_>(cs,p,z,src,next,(fuel-1) as nat);
    }}
}
}
