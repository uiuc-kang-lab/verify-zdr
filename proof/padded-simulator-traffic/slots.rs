//! Exact application slots for a reached alternate worker, including the adaptive second choice.
use vstd::prelude::*;
use confined_boundary::{effects::Hash,noise_nk::{Channel,Primitives}};
use roster::{Direction,stock,workers,two,second_mix,split_law,product::rows,first,odh_traffic,selected,wire_source};
use crate::generator::{self,frame};
use confined_boundary::effects::Io;
#[cfg(verus_keep_ghost)] use confined_boundary::{composition::Transport,handshake::Endpoint};
verus! {
pub open spec fn keys<P:Primitives>(a:two::Start,row:nat)->(Seq<u8>,Seq<u8>) {
    let u=rows::key(a.law,row);let x=(a.callers)(rows::context(a.law,row));
    let n=a.law.setup(u).public().names;let v=first::honest(a.law,u);
    let z=odh_traffic::flight::<P>(a.law.group,x,n,v.1);
    split_law::derive(second_mix::mac::<P>(),second_mix::derive(second_mix::mac::<P>(),v.0,z.input).0)
}
// Recover both traffic coordinates from the two actual source handshake write
// witnesses and the matching client/server transport splits at their final CK.
pub proof fn provenance<P:Primitives>(a:two::Start,j:nat,client:Channel<P>,server:Channel<P>,
    ci:Seq<u8>,se:Seq<u8>,first_packet:Seq<u8>,ck1:Seq<u8>,h1:Seq<u8>,
    second_packet:Seq<u8>,ck2:Seq<u8>,h2:Seq<u8>)
    requires ({
        let u=rows::key(a.law,j);let x=(a.callers)(rows::context(a.law,j));
        let setup=a.law.setup(u);let n=setup.public().names;let g=a.law.group;
        &&& a.law.h==second_mix::mac::<P>()
        &&& P::public_model(ci)==n.0@ && P::public_model(se)==(g.public)(x.ephemeral)@
        &&& P::dh_model(ci,n.1@)==Some((g.encode)(g.shared(setup.keys)))
        &&& P::dh_model(se,n.0@)==Some((g.encode)((g.dh)(x.ephemeral,n.0)))
        &&& roster::noise::write_relation::<P>(roster::noise::protocol_model(),odh_traffic::initial::<P>(x,n),
            ci,n.1@,first_packet,ck1,h1)
        &&& roster::noise::write_relation::<P>(ck1,h1,se,n.0@,second_packet,ck2,h2)
        &&& second_mix::client_keys(client,ck2) && second_mix::server_keys(server,ck2)
    }),
    ensures (client.send_key(),client.receive_key())==keys::<P>(a,j)
        && (server.receive_key(),server.send_key())==keys::<P>(a,j),
{
    odh_traffic::reached::<P>(a.law,rows::key(a.law,j),(a.callers)(rows::context(a.law,j)),
        ci,se,first_packet,ck1,h1,second_packet,ck2,h2);
}
pub open spec fn selects(m:Option<selected::Send>,d:Direction,cap:u32)->bool {
    m matches Some(msg) && msg.operand(false)==stock::public_operand(d,cap)
}
pub open spec fn agrees<P:Primitives>(k:Seq<u8>,d:Direction,cap:u32)->bool {
    let m=stock::public_operand(d,cap);P::seal_model(k,0,seq![],m)==wire_source::seal(k,m)
}
pub open spec fn enrolled<P:Primitives>(w:workers::Worker,h:workers::Views,j:nat,req:u32,res:u32,
    client:Channel<P>,server:Channel<P>)->bool
{
        let f=(w.choose)(h);let a=two::start(w.law,f);let k=keys::<P>(a,j);
        let v=workers::view::<P>(w,h,j,false);
        let p=(f.policies)(rows::context(w.law,j));let ctx=(p.application)(v.history);
        &&& client.endpoint()==Endpoint::Client && server.endpoint()==Endpoint::Server
        &&& client.session()==server.session() && client.transcript()==server.transcript()
        &&& v.traffic.is_some() && selects(ctx.0,Direction::Initiator,req)
        &&& selects((ctx.1)(Some(frame::<P>(k.0,Direction::Initiator,req))),Direction::Responder,res)
        &&& client.send_key()==k.0 && server.receive_key()==k.0
        &&& client.receive_key()==k.1 && server.send_key()==k.1
        &&& !client.send_used() && !client.receive_used() && !client.failed()
        &&& !server.send_used() && !server.receive_used() && !server.failed()
        &&& agrees::<P>(k.0,Direction::Initiator,req) && agrees::<P>(k.1,Direction::Responder,res)
}
pub proof fn alternate<P:Primitives,D:Hash>(w:workers::Worker,h:workers::Views,j:nat,req:u32,res:u32,
    client:Channel<P>,server:Channel<P>,q:Seq<u8>,r:Seq<u8>,ack:Seq<u8>)
    requires enrolled::<P>(w,h,j,req,res,client,server),
        q==frame::<P>(client.send_key(),Direction::Initiator,req),
        r==frame::<P>(server.send_key(),Direction::Responder,res),
        ack==confined_boundary::effects::frame(D::digest(r.skip(4))@),
    ensures workers::view::<P>(w,h,j,false).traffic==Some((Some(q),Some(r)))
        && ack==confined_boundary::effects::frame(D::digest(workers::view::<P>(w,h,j,false).traffic.unwrap().1.unwrap().skip(4))@),
{}

// Synchronous composition of the three role-local calls for a reached intact exchange.
// The roster coordinates are erased; neither endpoint can inspect them.
pub fn exchange<P:Primitives,I:Io,D:Hash>(client:Channel<P>,server:Channel<P>,io:&mut I,
    req:u32,res:u32,Ghost(w):Ghost<workers::Worker>,Ghost(h):Ghost<workers::Views>,Ghost(j):Ghost<nat>)
    ->(out:Option<(Vec<u8>,Vec<u8>,bool)>)
    requires stock::supported(Direction::Initiator,req),stock::supported(Direction::Responder,res),
        enrolled::<P>(w,h,j,req,res,client,server),
    ensures out.is_none() ==> final(io).observed()==old(io).observed(),
        out matches Some((q,r,ok)) ==> workers::view::<P>(w,h,j,false).traffic==Some((Some(q@),Some(r@)))
            && confined_boundary::effects::extension(old(io).observed(),final(io).observed(),
                    confined_boundary::effects::frame(D::digest(r@.skip(4))@))
            && (ok ==> final(io).observed()==old(io).observed()+confined_boundary::effects::frame(D::digest(r@.skip(4))@)),
{
    let ghost c=client;let ghost s=server;
    let (q,pending)=generator::request(client,req,res)?;
    let r=generator::respond(server,req,res,&q)?;
    let ok=pending.finish::<I,D>(io,&r);
    proof {
        alternate::<P,D>(w,h,j,req,res,c,s,q@,r@,confined_boundary::effects::frame(D::digest(r@.skip(4))@));
    }
    Some((q,r,ok))
}
}
