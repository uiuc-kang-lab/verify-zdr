//! Exterior positive returns on an already faulted ticket.
use vstd::prelude::*;
use confined_boundary::stream::Raw;
use crate::{fragments as f,multiplexed_session_relay as r,raw_history as h,raw_experiment as a,
    demand as d,wire_port::Read};
verus! {
pub struct Tagged {pub route:f::Binding,pub public:h::Physical}
pub enum Return {Unbound,Empty,Positive(Tagged)}
pub fn positive(table:&[f::Binding],entry:usize,want:f::Recipient,relay:&mut r::Relay,k:Read,cut:usize,demand:usize)
    ->(out:Return)
    requires r::legal(old(relay).history()),f::distinct(table@),want.address.socket==k.socket,demand>0,
    ensures r::legal(final(relay).history()),
        (out is Unbound)==(entry>=table.len() || table@[entry as int].recipient!=want),
        out matches Return::Positive(p) ==> p.route==table@[entry as int] && p.public.ticket==k && p.public.cut==cut && p.public.demand==demand &&
            (p.public.returned matches d::RawRow::Bytes(b) && 0<b.len()<=demand &&
            r::batch(old(relay).history(),final(relay).history(),table@[entry as int].connection,want.to_service,false,b@)),
        out is Empty ==> final(relay).history()==old(relay).history(),
{
    let mut buffer=vec![0u8;demand];
    match f::receive(table,entry,want,relay,&mut buffer,demand){
        None=>Return::Unbound,Some(0)=>{
            proof {assert(final(relay).history() =~= old(relay).history());}
            Return::Empty
        },Some(n)=>{
            buffer.truncate(n);
            Return::Positive(Tagged{route:table[entry],public:h::Physical{ticket:k,cut,demand,returned:d::RawRow::Bytes(buffer)}})
        }
    }
}
// 'base' is the absolute stream offset of this frame at enrollment. A later
// transport read uses its own physical demand, independently of the retired budget.
pub open spec fn observe<S:Raw,T,B>(z:h::Observer,s:a::State<S,T,B>,binding:f::Binding,base:nat,
    old:Seq<r::Byte>,t:Seq<r::Byte>,actual:Tagged)->Option<a::State<S,T,B>> {
    let p=actual.public;let k=p.ticket;let i=k.socket as int;
    match (h::turn(z,s.history).0,p.returned){
        (Some((_,signal,h::Choice::Receive(asked))),d::RawRow::Bytes(b))
            if actual.route==binding && asked==k && binding.recipient.address.socket==k.socket && i<s.lanes.len() && s.lanes[i].key()==k &&
                s.lanes[i].failed() && 0<b.len()<=p.demand &&
                base+p.cut==r::reads(old,binding.connection,binding.recipient.to_service).len() &&
                r::legal(t) && r::batch(old,t,binding.connection,binding.recipient.to_service,false,b@)=>
            Some(a::State{history:s.history.push(h::row(signal,p)),..s}),
        _=>None,
    }
}
pub proof fn visible<S:Raw,T,K,B,C>(p:a::Runtime<T,K,B,C>,s:a::State<S,T,B>,binding:f::Binding,base:nat,
    old:Seq<r::Byte>,t:Seq<r::Byte>,event:Tagged,x:a::Tick<S,K,C>)
    requires observe(p.observer,s,binding,base,old,t,event).is_some(),
    ensures ({
        let n=observe(p.observer,s,binding,base,old,t,event).unwrap();
        &&& n.history.last().public==h::Event::Physical(event.public) && n.history.last().private.len()==0
        &&& h::project(n.history)==h::project(s.history) && n.core==s.core && n.actor==s.actor && n.lanes==s.lanes
        &&& h::accounting(n.history)==h::accounting(s.history)+h::copies(event.public)
        &&& h::decisions(p.observer,n.history)==h::decisions(p.observer,s.history)+h::turn(p.observer,s.history).1
        &&& a::step(p,s,x).is_none()
    }),
{
    let n=observe(p.observer,s,binding,base,old,t,event).unwrap();assert(n.history.drop_last() =~= s.history);
    f::continuation(p,s,x,event.public.ticket.socket as int);
}
pub proof fn stale<S:Raw,T,B>(z:h::Observer,s:a::State<S,T,B>,bound:f::Binding,base:nat,
    old:Seq<r::Byte>,t:Seq<r::Byte>,actual:Tagged)
    requires actual.route.recipient.epoch!=bound.recipient.epoch || actual.route.recipient.address!=bound.recipient.address
        || actual.route.connection!=bound.connection || actual.route.recipient.to_service!=bound.recipient.to_service,
    ensures observe(z,s,bound,base,old,t,actual).is_none(),
{}
pub proof fn next_offset<S:Raw,T,B>(z:h::Observer,s:a::State<S,T,B>,binding:f::Binding,base:nat,
    old:Seq<r::Byte>,mid:Seq<r::Byte>,t:Seq<r::Byte>,x:Tagged,y:Tagged)
    requires observe(z,s,binding,base,old,mid,x).is_some(),
        observe(z,observe(z,s,binding,base,old,mid,x).unwrap(),binding,base,mid,t,y).is_some(),
    ensures y.public.cut as int==x.public.cut+h::width(x.public),
{
    let id=binding.connection;let d=binding.recipient.to_service;
    let b=x.public.returned->Bytes_0;r::batch_projection(old,mid,id,d,false,b@,id,d,false);
}
}
