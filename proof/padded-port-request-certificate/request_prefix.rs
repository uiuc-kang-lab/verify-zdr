//! Complete both Noise slots and expose the first eleven bytes of the same protected request.
use vstd::prelude::*;
use confined_boundary::{effects::{self,Hash},noise_nk as noise};
use crate::{addressed::Address,application as a,bound,dispatch,flights::{self,session::lane::Lane},forward::PublicPort,
    joint as g,network_ideal as net,offer_buffer as o,operands,port,population as pop,prefix,queue_game as e,read,rows,
    routing as r,schedule as s,session_row,stopped,weighted,workers as w};
use roster::product::rows as tickets;
#[cfg(verus_keep_ghost)] use confined_boundary::composition::Transport;
verus! {
pub open spec fn k(phase:u8)->port::Read{port::Read{socket:0,phase,offset:0,budget:if phase==3 {11usize}else{53usize}}}
pub struct Started<N:noise::Primitives>{
    pub first:Ghost<prefix::Record<N>>,pub second:Ghost<flights::Second<N>>,pub lane:Lane<N>,pub issued:port::Reply,pub one:port::Reply,pub two:port::Reply,
}
pub open spec fn started<N:noise::Primitives>(st:Started<N>)->bool{
    let f=st.first@.first;let s=st.second@;let l=st.lane;
    &&& st.issued==st.first@.issued && s.approved()==f.approved() && s.approved().first()==f.packet()
    &&& s.kept().session()==f.held().session() && s.kept().transcript()==seq![f.packet(),s.packet()]
    &&& f.flight().bytes().len()==52 && s.flight().bytes().len()==52 && s.flight().socket()==0 && s.flight().phase()==2
    &&& port::result(k(1),Some(st.one))==Some(port::slice(f.flight().bytes(),k(1)))
    &&& port::result(k(2),Some(st.two))==Some(port::slice(s.flight().bytes(),k(2)))
    &&& l.valid() && l.request().is_some() && l.current(k(3)) && l.owner()==0 && l.response().is_none()
    &&& l.request().unwrap().right().channel()==Some(s.kept()) && l.request().unwrap().left().approval()==s.approved().approval()
}
pub fn start<N:noise::Primitives,R:read::Stop>(rec:prefix::Record<N>,ctx:usize,nonce:[u8;32],rule:&R)->(out:Option<Started<N>>)
    requires prefix::genuine(rec,ctx,nonce),
    ensures out matches Some(st) ==> started(st) && st.first@==rec &&
        st.second@.flight().bytes()==stopped::cut(effects::frame(st.second@.packet()),rule.rule()),
{
    let ghost keep=rec;
    let one=port::flight(rec.first.public(),port::Read{socket:0,phase:1,offset:0,budget:53});
    let second=flights::respond(rec.first,rule)?;let ghost saved=second;
    let two=port::flight(second.public(),port::Read{socket:0,phase:2,offset:0,budget:53});
    let lane=Lane::start(second)?;
    Some(Started{first:Ghost(keep),second:Ghost(saved),lane,issued:rec.issued,one,two})
}
pub struct Evidence<N:noise::Primitives>{
    pub original:prefix::Evidence<N>,pub st:Started<N>,pub operands:operands::Trace,pub part:port::Reply,
}
pub open spec fn ready<N:noise::Primitives>(w:w::Worker,j:nat,x:Evidence<N>,rules:o::Rules)->bool{
    let st=x.st;let f=st.first@.first;let s=st.second@;let q=st.lane.request().unwrap();
    let p=((w.choose)(seq![]).policies)(tickets::context(w.law,j));let names=w.law.setup(tickets::key(w.law,j)).public().names;
    let offered=stopped::offered(p,names.1);let one=stopped::first_read(p,offered,f.packet());
    &&& started(st) && st.first@==x.original.rec && prefix::aligned::<N>(w,j,x.original,rules)
    &&& s.flight().bytes()==stopped::cut(effects::frame(s.packet()),(p.second_read)(one.offer.unwrap(),one.first.unwrap()))
    &&& operands::aligned::<N>(w,seq![],j,f.packet(),s.packet(),x.operands)
    &&& session_row::request(q,w,seq![],j) && q.buffer().wire().len()>11
    &&& port::result(k(3),Some(x.part))==Some(port::slice(q.buffer().wire(),k(3)))
}
// Call the original role-local read, with only the request selection and send-key premises.
pub fn serve<N:noise::Primitives>(st:&mut Started<N>,Ghost(w):Ghost<w::Worker>,Ghost(j):Ghost<nat>,Ghost(l):Ghost<a::State>)->(part:port::Reply)
    requires started(*old(st)),l.0.len()>0,l.0[0]==w::view::<N>(w,seq![],j,false),session_row::request(old(st).lane.request().unwrap(),w,seq![],j),
    ensures port::result(k(3),Some(part))==Some(port::slice(old(st).lane.request().unwrap().buffer().wire(),k(3))),
{
    let ghost q=st.lane.request().unwrap();proof { session_row::first(q,w,seq![],j); }
    let ghost empty:w::Views=seq![];let part=session_row::served(&mut st.lane,port::Read{socket:0,phase:3,offset:0,budget:11},Ghost(w),Ghost(empty),Ghost(j),Ghost(l));
    part
}
pub open spec fn wired<N:noise::Primitives,P:PublicPort<Command=port::Command,Reply=port::Reply>>(start:P::State,x:Evidence<N>)->bool{
    let(one,a)=P::transition(start,port::Command::Issue(0,x.original.nonce));
    let(two,b)=P::transition(one,port::Command::Fragment(k(1)));
    let(three,c)=P::transition(two,port::Command::Fragment(k(2)));
    a==x.st.issued && b==x.st.one && c==x.st.two && P::transition(three,port::Command::Fragment(k(3))).1==x.part
}
pub proof fn request_bytes<N:noise::Primitives>(w:w::Worker,j:nat,x:Evidence<N>,rules:o::Rules)
    requires ready::<N>(w,j,x,rules),
    ensures ({
        let v=w::view::<N>(w,seq![],j,false);let st=x.st;let f=st.first@.first;let h=st.second@;let t=st.lane.request().unwrap().buffer().wire();
        &&& v.history.offer.is_some() && v.history.offer.unwrap().len()<16565
        &&& v.history.offer==o::accepted(Some((0,x.original.nonce)),port::offer(Some(st.issued)),rules(0))
        &&& v.history.first==Some(f.flight().bytes()) && v.history.second==Some(h.flight().bytes()) && v.traffic.unwrap().0==Some(t)
        &&& port::result(k(1),Some(st.one))==Some(r::Answer::Bytes(f.flight().bytes(),true))
        &&& port::result(k(2),Some(st.two))==Some(r::Answer::Bytes(h.flight().bytes(),true))
        &&& port::result(k(3),Some(x.part))==Some(r::Answer::Bytes(t.take(11),false))
    }),
{
    prefix::route::<N>(w,j,x.original,rules);
    let st=x.st;let f=st.first@.first;let h=st.second@;let q=st.lane.request().unwrap();
    let p=((w.choose)(seq![]).policies)(tickets::context(w.law,j));let names=w.law.setup(tickets::key(w.law,j)).public().names;
    let offer=stopped::offered(p,names.1);let full=effects::frame(f.packet());
    assert(full.len()==52) by {assert(noise::write_relation::<N>(noise::protocol_model(),
        roster::odh_traffic::initial::<N>(((w.choose)(seq![]).callers)(tickets::context(w.law,j)),names),x.original.secret,names.1@,f.packet(),x.original.ck,x.original.end));}
    assert(full.take(52) =~= full);assert(stopped::first_read(p,offer,f.packet()).first==Some(full));
    operands::second_slot::<N>(w,seq![],j,h,x.operands);session_row::first(q,w,seq![],j);
    assert(f.flight().bytes().skip(0) =~= f.flight().bytes());assert(h.flight().bytes().skip(0) =~= h.flight().bytes());
    assert(q.buffer().wire().skip(0) =~= q.buffer().wire());
}
pub open spec fn five(vote:spec_fn(s::Trace)->bool)->s::Schedule {
    s::Schedule{env:|h:s::Trace|if h.len()<5 {Some(((),seq![]))}else{None},
        host:|h:g::HostHistory<s::Public>,_| if h.len()==0{s::Action::NextLaunch}else{s::Action::Read(r::Read{address:0,budget:if h.len()==1{16565}else if h.len()<4{53}else{11}})},test:vote}
}

pub proof fn covered<N:noise::Primitives,P:PublicPort<Command=port::Command,Reply=port::Reply>,D:Hash>(w:w::Worker,j:nat,
    u:Evidence<N>,rules:o::Rules,idx:Seq<Address>,q:e::State<()>,vote:spec_fn(s::Trace)->bool,start:P::State,coins:Seq<net::Coin>)
    requires ready::<N>(w,j,u,rules),wired::<N,P>(start,u),coins.len()==5,coins[0].1==u.original.nonce@,
        crate::reader::well_formed(seq![w::view::<N>(w,seq![],j,false)]),
    ensures ({
        let v=seq![w::view::<N>(w,seq![],j,false)];let z=five(vote);let t=a::trial(v,idx,q,z,5);let x=net::initial::<P>(q,start);
        let left=g::run(a::world::<D>(),t.env,t.host,t.state,seq![],t.tape);
        &&& port::supply::<P,D>(t.state,x,rules,z,t.tape,coins)
        &&& left.len()==5
        &&& left[2].public==s::Public::Read(r::Read{address:0,budget:53},r::Answer::Bytes(u.st.first@.first.flight().bytes(),true))
        &&& left[3].public==s::Public::Read(r::Read{address:0,budget:53},r::Answer::Bytes(u.st.second@.flight().bytes(),true))
        &&& left[4].public==s::Public::Read(r::Read{address:0,budget:11},r::Answer::Bytes(u.st.lane.request().unwrap().buffer().wire().take(11),false))
        &&& left==g::run(net::world::<P,D>(idx,port::generator::<P>(rules)),t.env,t.host,x,seq![],coins)
    }),
{
    let b:Seq<u8>=seq![];let v=seq![w::view::<N>(w,seq![],j,false)];let z=five(vote);let t=a::trial(v,idx,q,z,5);
    let l=t.state;let x=net::initial::<P>(q,start);let gen=port::generator::<P>(rules);
    let launch=s::Action::NextLaunch;let read=s::Action::Read(r::Read{address:0,budget:16565});let nonce=u.original.nonce;
    request_bytes::<N>(w,j,u,rules);dispatch::initial::<P>(v,idx,q,start);
    assert(exists|k:[u8;32]| k@==coins[0].1 && v[0].history.offer==o::accepted(Some((0,k)),
        port::offer(Some(#[trigger] P::transition(x.0.1,port::Command::Issue(0,k)).1)),rules(0)));
    o::challenge(x.1,nonce);port::step::<P,D>(l,x,rules,launch,coins[0],b);
    let sw=a::world::<D>();let iw=net::world::<P,D>(idx,gen);
    let l1=sw(l,b,launch,()).0;let x1=iw(x,b,launch,coins[0]).0;
    let a1=P::transition(start,port::Command::Issue(0,nonce)).0;
    assert(x1.0.1==a1);assert(v.take(1) =~= v);
    port::step::<P,D>(l1,x1,rules,read,coins[1],b);
    let l2=sw(l1,b,read,()).0;let x2=iw(x1,b,read,coins[1]).0;
    let offer=v[0].history.offer.unwrap();assert(offer.skip(0) =~= offer);assert(x2.0.1==a1);
    let f1=u.st.first@.first.flight().bytes();let f2=u.st.second@.flight().bytes();let f3=u.st.lane.request().unwrap().buffer().wire();
    let q1=r::Read{address:0,budget:53};let r1=s::Action::Read(q1);assert(f1.skip(0) =~= f1);
    assert(x2.1.0.cursors[0]==r::Cursor{phase:1,offset:0});assert(port::query(x2.1.0,q1)==Some(k(1)));
    assert(port::reached::<P>(l2,x2,rules,r1,coins[2]));
    port::step::<P,D>(l2,x2,rules,r1,coins[2],b);
    let l3=sw(l2,b,r1,()).0;let x3=iw(x2,b,r1,coins[2]).0;
    assert(l3.2.h[2].public==s::Public::Read(q1,r::Answer::Bytes(f1,true)));
    let a2=P::transition(a1,port::Command::Fragment(k(1))).0;assert(x3.0.1==a2);
    let q2=r::Read{address:0,budget:53};let r2=s::Action::Read(q2);assert(f2.skip(0) =~= f2);
    assert(x3.1.0.cursors[0]==r::Cursor{phase:2,offset:0});assert(port::query(x3.1.0,q2)==Some(k(2)));
    assert(port::reached::<P>(l3,x3,rules,r2,coins[3]));
    port::step::<P,D>(l3,x3,rules,r2,coins[3],b);
    let l4=sw(l3,b,r2,()).0;let x4=iw(x3,b,r2,coins[3]).0;
    assert(l4.2.h[3].public==s::Public::Read(q2,r::Answer::Bytes(f2,true)));
    let a3=P::transition(a2,port::Command::Fragment(k(2))).0;assert(x4.0.1==a3);
    let q3=r::Read{address:0,budget:11};let r3=s::Action::Read(q3);assert(f3.skip(0) =~= f3);
    assert(x4.1.0.cursors[0]==r::Cursor{phase:3,offset:0});assert(port::query(x4.1.0,q3)==Some(k(3)));
    assert(port::reached::<P>(l4,x4,rules,r3,coins[4]));
    port::step::<P,D>(l4,x4,rules,r3,coins[4],b);
    let l5=sw(l4,b,r3,()).0;let x5=iw(x4,b,r3,coins[4]).0;
    assert(l5.2.h[4].public==s::Public::Read(q3,r::Answer::Bytes(f3.take(11),false)));
    let a4=P::transition(a3,port::Command::Fragment(k(3))).0;assert(x5.0.1==a4);
    assert(l1.2.h.drop_last() =~= l.2.h);
    assert(l2.2.h.drop_last() =~= l1.2.h);
    assert(l3.2.h.drop_last() =~= l2.2.h);
    assert(l4.2.h.drop_last() =~= l3.2.h);
    assert(l5.2.h.drop_last() =~= l4.2.h);
    reveal_with_fuel(port::supply,6);reveal_with_fuel(g::run,6);reveal_with_fuel(a::launches,5);
    assert(port::supply::<P,D>(l,x,rules,z,t.tape,coins));
    port::histories::<P,D>(l,x,rules,z,t.tape,coins);
}
pub proof fn certificate<N:noise::Primitives,P:PublicPort<Command=port::Command,Reply=port::Reply>,D:Hash>(w:w::Worker,idx:Seq<Address>,
    q:e::State<()>,vote:spec_fn(s::Trace)->bool,y:bound::Setup<P>,rules:o::Rules,safe:spec_fn(w::Rows)->bool,witness:spec_fn(w::Rows)->Evidence<N>)
    requires weighted::supported::<N>(seq![w]),
        forall|i:int|0<=i<pop::rows(seq![w]).len() && #[trigger] pop::rows(seq![w])[i].1>0 && safe(pop::rows(seq![w])[i].0) ==> {
            let u=pop::rows(seq![w])[i].0;let ev=witness(u);
            &&& ready::<N>(w,u[0],ev,rules) && wired::<N,P>((y.port)(u),ev) && (y.coins)(u,0).1==ev.original.nonce@
        },
    ensures weighted::certifies::<N,P,D>(seq![w],idx,q,five(vote),5,y,rules,safe),
        g::shared_bit::passes(pop::rows(seq![w]),bound::missed::<N,P,D>(seq![w],idx,q,five(vote),5,y,port::generator::<P>(rules)))
            <=g::shared_bit::passes(pop::rows(seq![w]),|u:w::Rows|!safe(u)),
{
    let ws=seq![w];let z=five(vote);let law=pop::rows(ws);
    assert forall|i:int|0<=i<law.len() && #[trigger] law[i].1>0 && safe(law[i].0) implies
        weighted::covered::<N,P,D>(ws,idx,q,z,5,y,rules)(law[i].0) by{
        let u=law[i].0;rows::enumerated(ws,i);rows::views::<N>(ws,u,false);
        assert(ws.drop_last() =~= seq![]);assert(u.drop_last() =~= seq![]);reveal_with_fuel(w::views,2);
        assert(w::views::<N>(ws,u,false) =~= seq![w::view::<N>(w,seq![],u[0],false)]);
        covered::<N,P,D>(w,u[0],witness(u),rules,idx,q,vote,(y.port)(u),Seq::new(5,|j:int|(y.coins)(u,j as nat)));
    }
    weighted::ceiling::<N,P,D>(ws,idx,q,z,5,y,rules,safe);
}
}
