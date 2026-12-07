//! A launch, a complete offer read, and eleven bytes of the enrolled first Noise flight.
use vstd::prelude::*;
use confined_boundary::{effects::{self,Hash},noise_nk::{self as noise,Handshake},policy};
use crate::{addressed::Address,application as a,bound,certificate as cert,dispatch,flights,forward::PublicPort,
    ideal,joint as g,network_ideal as net,nitro_client::{Attested,Authority,Initiator},offer_buffer as o,operands,port,
    population as pop,queue_game as e,read,rows,routing as r,schedule as s,server,stopped,weighted,workers as w};
use roster::{product::rows as tickets,odh_traffic,second_mix};
use issued_outputs::AnswerView;
verus! {
pub open spec fn query()->port::Read{port::Read{socket:0,phase:1,offset:0,budget:11usize}}
pub struct Record<N:noise::Primitives>{pub first:flights::First<N>,pub issued:port::Reply,pub fragment:port::Reply}
pub open spec fn genuine<N:noise::Primitives>(rec:Record<N>,ctx:usize,nonce:[u8;32])->bool {
    let f=rec.first;
    &&& f.authorized() && f.flight().phase()==1 && f.flight().socket()==0
    &&& match rec.issued {port::Reply::Issued(0,c,k,Some(body))=>c==ctx && k==nonce &&
        f.held().encoded(body@) && confined_boundary::offer::valid(body@) && body@.subrange(4,36)==f.held().session().key@,_=>false}
    &&& port::result(query(),Some(rec.fragment))==Some(port::slice(f.flight().bytes(),query()))
}
pub fn capture<N:noise::Primitives,S:server::Primitives<Handshake=Handshake<N>>,A:Authority,I:Initiator<Handshake=Handshake<N>>,R:read::Stop>(
    service:&mut S,peer:&mut Attested<A,I>,expected:policy::Policy,nonce:[u8;32],ctx:usize,q:u32,r:u32,rule:&R)->(out:Option<Record<N>>)
    requires forall|b:Seq<u8>| #[trigger] I::digest(b)==S::digest(b),
    ensures out matches Some(rec) ==> genuine(rec,ctx,nonce) &&
        rec.first.flight().bytes()==stopped::cut(effects::frame(rec.first.packet()),rule.rule()) &&
        server::bound::<S>(rec.first.held(),&nonce,expected.deployment,q,r),
{
    let(held,issued)=port::issue(service,0,ctx,nonce,expected.deployment,q,r);let h=held?;
    proof{server::offered_binding::<S>(h.kept(),&nonce,expected.deployment,q,r,h.body());server::body_valid(h.kept(),h.body());}
    let first=flights::approve::<N,S,A,I,R>(h,peer,expected,&nonce,q,r,0,rule)?;
    let k=port::Read{socket:0,phase:1,offset:0,budget:11};
    let fragment=port::flight(first.public(),k);
    proof{match issued {port::Reply::Issued(..)=>{},_=>{}}}
    Some(Record{first,issued,fragment})
}
pub struct Evidence<N:noise::Primitives>{pub rec:Record<N>,pub context:usize,pub nonce:[u8;32],pub secret:Seq<u8>,pub ck:Seq<u8>,pub end:Seq<u8>}
pub open spec fn aligned<N:noise::Primitives>(w:w::Worker,j:nat,u:Evidence<N>,rules:o::Rules)->bool{
    let rec=u.rec;let f=rec.first;let following=(w.choose)(seq![]);let i=tickets::context(w.law,j);
    let setup=w.law.setup(tickets::key(w.law,j));let names=setup.public().names;let p=(following.policies)(i);let seen=stopped::offered(p,names.1);
    &&& genuine(rec,u.context,u.nonce) && rec.first.held().session().key==names.1
    &&& match rec.issued{port::Reply::Issued(_,_,_,Some(body))=>(p.offer)(names.1)==Some(body@),_=>false}
    &&& rules(0)==p.offer_read && stopped::accept(p,names.1,seen)
    &&& f.flight().bytes()==stopped::cut(effects::frame(f.packet()),(p.first_read)(seen.offer.unwrap())) && 11<f.flight().bytes().len()
    &&& w.law.h==second_mix::mac::<N>() && N::public_model(u.secret)==names.0@
    &&& N::dh_model(u.secret,names.1@)==Some((w.law.group.encode)(w.law.group.shared(setup.keys)))
    &&& noise::write_relation::<N>(noise::protocol_model(),odh_traffic::initial::<N>((following.callers)(i),names),u.secret,names.1@,f.packet(),u.ck,u.end)
}
pub open spec fn wired<N:noise::Primitives,P:PublicPort<Command=port::Command,Reply=port::Reply>>(start:P::State,u:Evidence<N>)->bool{
    let rec=u.rec;let pair=P::transition(start,port::Command::Issue(0,u.nonce));let next=pair.0;
    pair.1==rec.issued && P::transition(next,port::Command::Fragment(query())).1==rec.fragment
}
pub open spec fn three(vote:spec_fn(s::Trace)->bool)->s::Schedule {
    s::Schedule{env:|h:s::Trace|if h.len()<3 {Some(((),seq![]))}else{None},
        host:|h:g::HostHistory<s::Public>,_| if h.len()==0{s::Action::NextLaunch}else{s::Action::Read(r::Read{address:0,budget:if h.len()==1{16565}else{11}})},test:vote}
}
pub proof fn route<N:noise::Primitives>(w:w::Worker,j:nat,u:Evidence<N>,rules:o::Rules)
    requires aligned::<N>(w,j,u,rules),
    ensures ({
        let rec=u.rec;let view=w::view::<N>(w,seq![],j,false);let first=rec.first.flight().bytes();
        &&& view.history.first==Some(first)
        &&& view.history.offer.is_some() && view.history.offer.unwrap().len()<16565
        &&& view.history.offer==o::accepted(Some((0,u.nonce)),port::offer(Some(rec.issued)),rules(0))
        &&& port::result(query(),Some(rec.fragment))==Some(r::Answer::Bytes(first.take(11),false))
    }),
{
    let f=u.rec.first;let p=((w.choose)(seq![]).policies)(tickets::context(w.law,j));let k=w.law.setup(tickets::key(w.law,j)).public().names.1;
    let ent=cert::Entry{policy:p,key:k,nonce:u.nonce,context:u.context};
    match u.rec.issued{port::Reply::Issued(_,_,_,Some(body))=>{
        let raw=body@;assert(raw.len()<=16560);assert(effects::frame(raw).len()==4+raw.len());
        assert(cert::raw(0,ent,u.rec.issued));
    },_=>{}}
    cert::encoded(0,ent,u.rec.issued);cert::worker_offer::<N>(w,seq![],j);
    operands::first_slot::<N>(w,seq![],j,f,u.secret,u.ck,u.end);
    assert(f.flight().bytes().skip(0) =~= f.flight().bytes());
}
pub proof fn covered<N:noise::Primitives,P:PublicPort<Command=port::Command,Reply=port::Reply>,D:Hash>(w:w::Worker,j:nat,
    u:Evidence<N>,rules:o::Rules,idx:Seq<Address>,q:e::State<()>,vote:spec_fn(s::Trace)->bool,start:P::State,coins:Seq<net::Coin>)
    requires aligned::<N>(w,j,u,rules),wired::<N,P>(start,u),coins.len()==3,coins[0].1==u.nonce@,
        crate::reader::well_formed(seq![w::view::<N>(w,seq![],j,false)]),
    ensures ({
        let v=seq![w::view::<N>(w,seq![],j,false)];let z=three(vote);let t=a::trial(v,idx,q,z,3);let x=net::initial::<P>(q,start);
        let left=g::run(a::world::<D>(),t.env,t.host,t.state,seq![],t.tape);
        &&& port::supply::<P,D>(t.state,x,rules,z,t.tape,coins)
        &&& left.len()==3 && left[2].public==s::Public::Read(r::Read{address:0,budget:11},r::Answer::Bytes(u.rec.first.flight().bytes().take(11),false))
        &&& left==g::run(net::world::<P,D>(idx,port::generator::<P>(rules)),t.env,t.host,x,seq![],coins)
    }),
{
    let b:Seq<u8>=seq![];let v=seq![w::view::<N>(w,seq![],j,false)];let z=three(vote);let t=a::trial(v,idx,q,z,3);
    let l=t.state;let x=net::initial::<P>(q,start);let gen=port::generator::<P>(rules);let read=s::Action::Read(r::Read{address:0,budget:16565});
    let last=s::Action::Read(r::Read{address:0,budget:11});let launch=s::Action::NextLaunch;
    route::<N>(w,j,u,rules);dispatch::initial::<P>(v,idx,q,start);
    assert(exists|k:[u8;32]| k@==coins[0].1 && v[0].history.offer==o::accepted(Some((0,k)),
        port::offer(Some(#[trigger] P::transition(x.0.1,port::Command::Issue(0,k)).1)),rules(0)));
    o::challenge(x.1,u.nonce);port::step::<P,D>(l,x,rules,launch,coins[0],b);
    let sw=a::world::<D>();let iw=net::world::<P,D>(idx,gen);
    let l1=sw(l,b,launch,()).0;let x1=iw(x,b,launch,coins[0]).0;
    let next=P::transition(start,port::Command::Issue(0,u.nonce)).0;
    assert(x1.0.1==next);assert(v.take(1) =~= v);
    port::step::<P,D>(l1,x1,rules,read,coins[1],b);
    let l2=sw(l1,b,read,()).0;let x2=iw(x1,b,read,coins[1]).0;let offer=v[0].history.offer.unwrap();
    assert(offer.skip(0) =~= offer);assert(x2.0.1==next);assert(x2.1.0.cursors[0]==r::Cursor{phase:1,offset:0});
    assert(port::query(x2.1.0,r::Read{address:0,budget:11})==Some(query()));
    assert(port::reached::<P>(l2,x2,rules,last,coins[2]));
    port::step::<P,D>(l2,x2,rules,last,coins[2],b);
    let l3=sw(l2,b,last,()).0;let f=u.rec.first.flight().bytes();assert(f.skip(0) =~= f);
    assert(l3.2.h[2].public==s::Public::Read(r::Read{address:0,budget:11},r::Answer::Bytes(f.take(11),false)));
    assert(l1.2.h.drop_last() =~= l.2.h);assert(l2.2.h.drop_last() =~= l1.2.h);
    reveal_with_fuel(port::supply,4);reveal_with_fuel(g::run,4);reveal_with_fuel(a::launches,3);
    assert(port::supply::<P,D>(l,x,rules,z,t.tape,coins));
    port::histories::<P,D>(l,x,rules,z,t.tape,coins);
}
pub proof fn certificate<N:noise::Primitives,P:PublicPort<Command=port::Command,Reply=port::Reply>,D:Hash>(w:w::Worker,idx:Seq<Address>,
    q:e::State<()>,vote:spec_fn(s::Trace)->bool,y:bound::Setup<P>,rules:o::Rules,safe:spec_fn(w::Rows)->bool,witness:spec_fn(w::Rows)->Evidence<N>)
    requires weighted::supported::<N>(seq![w]),
        forall|i:int|0<=i<pop::rows(seq![w]).len() && #[trigger] pop::rows(seq![w])[i].1>0 && safe(pop::rows(seq![w])[i].0) ==> {
            let u=pop::rows(seq![w])[i].0;let ev=witness(u);
            &&& aligned::<N>(w,u[0],ev,rules) && wired::<N,P>((y.port)(u),ev) && (y.coins)(u,0).1==ev.nonce@
        },
    ensures weighted::certifies::<N,P,D>(seq![w],idx,q,three(vote),3,y,rules,safe),
        g::shared_bit::passes(pop::rows(seq![w]),bound::missed::<N,P,D>(seq![w],idx,q,three(vote),3,y,port::generator::<P>(rules)))
            <=g::shared_bit::passes(pop::rows(seq![w]),|u:w::Rows|!safe(u)),
{
    let ws=seq![w];let z=three(vote);let law=pop::rows(ws);
    assert forall|i:int|0<=i<law.len() && #[trigger] law[i].1>0 && safe(law[i].0) implies
        weighted::covered::<N,P,D>(ws,idx,q,z,3,y,rules)(law[i].0) by{
        let u=law[i].0;rows::enumerated(ws,i);rows::views::<N>(ws,u,false);
        assert(ws.drop_last() =~= seq![]);assert(u.drop_last() =~= seq![]);reveal_with_fuel(w::views,2);
        assert(w::views::<N>(ws,u,false) =~= seq![w::view::<N>(w,seq![],u[0],false)]);
        covered::<N,P,D>(w,u[0],witness(u),rules,idx,q,vote,(y.port)(u),Seq::new(3,|j:int|(y.coins)(u,j as nat)));
    }
    weighted::ceiling::<N,P,D>(ws,idx,q,z,3,y,rules,safe);
}
}
