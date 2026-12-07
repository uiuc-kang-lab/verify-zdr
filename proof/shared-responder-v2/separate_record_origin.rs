//! Compare independently held registered endpoints using only their actual addressed application frames.
use confined_boundary::{composition::{Handler,Transport},effects::{self,Io,Hash,measured_prelude::owned},
    noise_nk as nk,records,server};
use vstd::prelude::*;

verus! {
pub open spec fn roundtrip<K:nk::Primitives>()->bool {
    &&& forall|x:Seq<u8>| #[trigger] K::sha(x).len()==32
    &&& forall|key:Seq<u8>,record:Seq<u8>| key.len()==32 && record.len()<=65519 ==>
        #[trigger] K::open_model(key,0,Seq::empty(),K::seal_model(key,0,Seq::empty(),record))==Some(record)
}

pub open spec fn paired<'p,'s,K:nk::Primitives,S:server::Primitives<Handshake=nk::Handshake<K>>,H:Handler>(
    peer:owned::ExternalClient<'p,K>,cert:owned::SourceAuthorized<'s,S,K,H>)->bool {
    let worker=cert.finished().worker();
    &&& peer.ready() && peer.originated() && cert.valid()
    &&& peer.address()==cert.finished().address()
    &&& peer.link()==(worker.channel().session(),worker.channel().transcript())
}
/// Bind a locally received second frame to the certified service using its selected epoch and enrolled address.
pub fn accept<'p,'s,K:nk::Primitives,S:server::Primitives<Handshake=nk::Handshake<K>>,H:Handler>(
    peer:&mut issued_outputs::peer_transport::PeerTransport<'p,K>,ctx:usize,
    Ghost(cert):Ghost<owned::SourceAuthorized<'s,S,K,H>>)->(out:Option<owned::ExternalClient<'p,K>>)
    requires old(peer).valid(),cert.valid(),cert.finished().second().len()==48,
        old(peer).peer().origin().address()==cert.finished().address(),
        old(peer).peer().origin().start().binding()==cert.finished().worker().channel().session(),
        old(peer).peer().origin().delivery().2==cert.finished().first(),
        old(peer).source().is_prefix_of(effects::frame(cert.finished().second())),
    ensures out.is_some()==old(peer).peer().eligible(ctx),final(peer).valid(),
        out matches Some(c) ==> paired(c,cert) && old(peer).peer().prefix()==effects::frame(cert.finished().second())
            && c.address().0==ctx,
{
    let out=peer.separate_client(ctx);
    if out.is_some(){
        proof {
            let wire=effects::frame(cert.finished().second());
            assert(old(peer).source() =~= wire);
            assert(wire.skip(4) =~= cert.finished().second());
        }
    }
    out
}

pub proof fn directions<'p,'s,K:nk::Primitives,S:server::Primitives<Handshake=nk::Handshake<K>>,H:Handler>(
    peer:owned::ExternalClient<'p,K>,cert:owned::SourceAuthorized<'s,S,K,H>)
    requires paired(peer,cert),nk::dh_agreement::<K>(),roundtrip::<K>(),
    ensures ({
        let local=peer.local();let channel=cert.finished().worker().channel();
        &&& local.send_key()==channel.receive_key() && local.receive_key()==channel.send_key()
        &&& channel.receive_key().len()==32 && channel.send_key().len()==32
    }),
{
    let c=cert.finished().worker().channel();
    assert(nk::issued_split(c));
    peer.agrees_with_issuer(c);
    let (s,ck,h,e,ck2,h2)=choose|s:Seq<u8>,ck:Seq<u8>,h:Seq<u8>,e:Seq<u8>,ck2:Seq<u8>,h2:Seq<u8>|
        nk::derived_server_keys(c,s,ck,h,e,ck2,h2);
    assert(c.receive_key()==nk::hkdf_first::<K>(ck2,Seq::empty()));
    assert(c.send_key()==nk::hkdf_second::<K>(ck2,Seq::empty()));
}

pub proof fn corresponding_record<K:nk::Primitives>(sender:nk::Channel<K>,receiver:nk::Channel<K>,
    sent:Seq<u8>,record:Seq<u8>,seen:Seq<u8>,opened:Seq<u8>)
    requires roundtrip::<K>(),sender.send_key()==receiver.receive_key(),receiver.receive_key().len()==32,
        sender.outgoing(sent,record),record.len()<=65519,receiver.incoming(seen)==Some(opened),
    ensures seen==sent ==> opened==record,
        opened!=record ==> seen!=sent && K::open_model(receiver.receive_key(),0,Seq::empty(),seen)==Some(opened),
{
    sender.packet_operations(sent,record);
    receiver.packet_operations(seen,opened);
    assert(K::open_model(sender.send_key(),0,Seq::empty(),sent)==Some(record));
}

/// The client writes from its own socket. The service certificate is erased before execution.
pub fn send<'p,'s,K:nk::Primitives,S:server::Primitives<Handshake=nk::Handshake<K>>,H:Handler,I:Io>(
    peer:owned::ExternalClient<'p,K>,id:[u8;8],body:&[u8],io:&mut I,
    Ghost(cert):Ghost<owned::SourceAuthorized<'s,S,K,H>>)->(out:owned::ClientWrite<'p,K>)
    requires paired(peer,cert),nk::dh_agreement::<K>(),roundtrip::<K>(),
    ensures out.attempted() matches Some((wire,record)) ==> ({
        let channel=cert.finished().worker().channel();
        &&& peer.local().outgoing(wire,record) && channel.incoming(wire)==Some(record)
        &&& records::request_valid(record,peer.limit() as usize) && record.subrange(1,9)==id@ && record.skip(9)==body@
        &&& wire.len()==25+body.len() && record.len()<=65519
        &&& effects::extension(old(io).observed(),final(io).observed(),effects::frame(wire))
    }),
{
    proof {directions(peer,cert);}
    let out=peer.send_registered(id,body,io);
    proof {
        if let Some((wire,record))=out.attempted(){
            let channel=cert.finished().worker().channel();
            peer.local().packet_operations(wire,record);channel.packet_operations(wire,record);
            assert(record.len()<=65519);
            assert(K::open_model(channel.receive_key(),0,Seq::empty(),wire)==Some(record));
        }
    }
    out
}

/// The server receives no client handle. A different invocation requires another locally accepted ciphertext.
pub fn serve<'p,'s,K:nk::Primitives,S:server::Primitives<Handshake=nk::Handshake<K>>,H:Handler,I:Io>(
    cert:owned::SourceAuthorized<'s,S,K,H>,ctx:usize,io:&mut I,Ghost(peer):Ghost<owned::ExternalClient<'p,K>>,
    Ghost(sent):Ghost<Seq<u8>>,Ghost(submitted):Ghost<Seq<u8>>)->(out:owned::ServiceStreamReport<'s,K,H>)
    requires paired(peer,cert),nk::dh_agreement::<K>(),roundtrip::<K>(),
        peer.local().outgoing(sent,submitted),submitted.len()<=65519,
    ensures ({
        let w=cert.finished().worker();
        &&& out.source()==w && final(io).received()==old(io).received()+out.received()
        &&& final(io).observed()==old(io).observed()+out.sent()
        &&& out.request_plain().is_some()==(out.after().calls()!=w.producer().calls())
        &&& out.request_plain() matches Some(opened) ==> ({
            let seen=out.request_wire().unwrap();
            &&& out.request_wire().is_some() && ctx==cert.finished().address().0 && out.received()==effects::frame(seen)
            &&& owned::stream_invocation(w,seen,opened,out.after())
            &&& seen==sent ==> opened==submitted
            &&& opened!=submitted ==> seen!=sent && K::open_model(w.channel().receive_key(),0,Seq::empty(),seen)==Some(opened)
        })
        &&& out.response_attempt() matches Some((wire,record)) ==> out.request_plain().is_some()
            && owned::stream_response(w,out.request_wire().unwrap(),out.request_plain().unwrap(),out.after(),wire,record)
            && out.sent().is_prefix_of(effects::frame(wire))
    }),
{
    proof {directions(peer,cert);}
    let out=cert.serve_stream(ctx,io);
    proof {
        if let Some(clear)=out.request_plain(){
            corresponding_record(peer.local(),cert.finished().worker().channel(),sent,submitted,out.request_wire().unwrap(),clear);
        }
    }
    out
}

/// The local response reader receives only its wire. The service report and authorized clear record are ghost inputs.
pub fn receive<'p,'s,K:nk::Primitives,S:server::Primitives<Handshake=nk::Handshake<K>>,H:Handler,I:Io,T:Hash>(
    reader:owned::LocalResponse<'p,K>,io:&mut I,Ghost(cert):Ghost<owned::SourceAuthorized<'s,S,K,H>>,
    Ghost(sent):Ghost<Seq<u8>>,Ghost(authorized):Ghost<Seq<u8>>)->(out:owned::LocalDelivery)
    requires reader.valid(),paired(reader.origin(),cert),nk::dh_agreement::<K>(),roundtrip::<K>(),
        cert.finished().worker().channel().outgoing(sent,authorized),authorized.len()<=65519,
    ensures out.response_record() matches Some(record) ==> ({
        let seen=out.response_wire().unwrap();let p=reader.origin().local();
        &&& out.response_wire().is_some() && final(io).received()==old(io).received()+effects::frame(seen)
        &&& records::response_valid(record,reader.request_id(),reader.answer_limit() as usize)
        &&& seen==sent ==> record==authorized
        &&& record!=authorized ==> seen!=sent && K::open_model(p.receive_key(),0,Seq::empty(),seen)==Some(record)
        &&& effects::extension(old(io).observed(),final(io).observed(),effects::frame(T::digest(seen)@))
        &&& out.delivered_record() matches Some((who,plain)) ==> who==cert.finished().address().1 && plain@==record
            && final(io).observed()==old(io).observed()+effects::frame(T::digest(seen)@)
    }),
    out.response_record().is_none() ==> out.delivered_record().is_none() && final(io).observed()==old(io).observed(),
{
    proof {directions(reader.origin(),cert);}
    let out=reader.receive::<I,T>(io);
    proof {
        if let Some(clear)=out.response_record(){
            corresponding_record(cert.finished().worker().channel(),reader.origin().local(),sent,authorized,out.response_wire().unwrap(),clear);
        }
    }
    out
}
pub struct Round<'s,K:nk::Primitives,H:Handler>{
    pub output:Option<(owned::Label,Vec<u8>)>,pub service_ack:Option<bool>,
    request:Ghost<Option<(Seq<u8>,Seq<u8>)>>,service:Ghost<owned::ServiceStreamReport<'s,K,H>>,
    client:Ghost<Option<owned::LocalDelivery>>,
}
impl<'s,K:nk::Primitives,H:Handler> Round<'s,K,H>{
    pub closed spec fn submitted(&self)->Option<(Seq<u8>,Seq<u8>)>{self.request@}
    pub closed spec fn handler(&self)->owned::ServiceStreamReport<'s,K,H>{self.service@}
    pub closed spec fn local(&self)->Option<owned::LocalDelivery>{self.client@}
    pub closed spec fn delivered(&self)->Option<(owned::Label,Vec<u8>)>{self.output}
    pub closed spec fn receipt(&self)->Option<bool>{self.service_ack}
}
/// Schedule the two independent endpoints. Even when the sender reports failure,
/// the other endpoint may act on bytes already delivered to its own stream.
pub fn returned_round<'p,'s,K:nk::Primitives,S:server::Primitives<Handshake=nk::Handshake<K>>,H:Handler,T:Hash,
    A:Io,B:Io,C:Io,R:Io>(peer:owned::ExternalClient<'p,K>,cert:owned::SourceAuthorized<'s,S,K,H>,
    ctx:usize,id:[u8;8],body:&[u8],request:&mut A,server:&mut B,client:&mut C,receipt:&mut R)
    ->(out:Round<'s,K,H>)
    requires paired(peer,cert),ctx==peer.address().0,nk::dh_agreement::<K>(),roundtrip::<K>(),
    ensures ({
        let service=out.handler();let w=cert.finished().worker();
        &&& service.source()==w && out.receipt().is_some()==service.returned().is_ok()
        &&& final(server).received()==old(server).received()+service.received() && final(server).observed()==old(server).observed()+service.sent()
        &&& out.submitted() matches Some((wire,record)) ==> ({
            &&& record.subrange(1,9)==id@ && record.skip(9)==body@ && peer.local().outgoing(wire,record)
            &&& effects::extension(old(request).observed(),final(request).observed(),effects::frame(wire))
            &&& service.request_plain() matches Some(opened) ==> ({
                let seen=service.request_wire().unwrap();
                &&& owned::stream_invocation(w,seen,opened,service.after())
                &&& seen==wire ==> opened==record
                &&& opened!=record ==> seen!=wire && K::open_model(w.channel().receive_key(),0,Seq::empty(),seen)==Some(opened)
            })
        })
        &&& out.delivered() matches Some((who,plain)) ==> ({
            let l=out.local().unwrap();let wire=l.response_wire().unwrap();
            &&& out.local().is_some() && out.submitted().is_some() && l.response_wire().is_some() && l.response_record()==Some(plain@)
            &&& who==peer.address().1 && records::response_valid(plain@,id@,peer.response_limit() as usize)
            &&& final(client).received()==old(client).received()+effects::frame(wire)
            &&& final(client).observed()==old(client).observed()+effects::frame(T::digest(wire)@)
            &&& service.response_attempt() matches Some((issued,authorized)) ==> ({
                &&& owned::stream_response(w,service.request_wire().unwrap(),service.request_plain().unwrap(),service.after(),issued,authorized)
                &&& wire==issued ==> plain@==authorized
                &&& plain@!=authorized ==> wire!=issued && K::open_model(peer.local().receive_key(),0,Seq::empty(),wire)==Some(plain@)
            })
        })
        &&& service.returned().is_err() ==> *final(receipt)==*old(receipt)
        &&& service.returned() matches Ok(wait) ==> ({
            &&& service.response_attempt().is_some() && final(receipt).observed()==old(receipt).observed()
            &&& wait.expected()==S::digest(service.response_attempt().unwrap().0)
            &&& (out.receipt()==Some(true))==(final(receipt).received()==old(receipt).received()+effects::frame(wait.expected()@))
        })
        &&& service.response_attempt().is_some() && service.write_calls().len()==3 && service.write_calls().last()==effects::Call::Flush(false)
            ==> service.sent()==effects::frame(service.response_attempt().unwrap().0) && out.receipt().is_none()
    }),
{
    proof{directions(peer,cert);}
    let sent=peer.send_registered(id,body,request);
    let handled=cert.serve_stream(ctx,server);
    proof {
        if let Some((wire,record))=sent.attempted(){
            if let Some(opened)=handled.request_plain(){
                corresponding_record(peer.local(),cert.finished().worker().channel(),wire,record,handled.request_wire().unwrap(),opened);
            }
        }
    }
    let source=Ghost(handled);let emitted=Ghost(sent.attempted());
    let (output,local)=match sent.into_reader(){
        None=>(None,Ghost(None)),
        Some(reader)=>{
            let accepted=reader.receive::<C,T>(client);
            proof {
                if let Some(clear)=accepted.response_record(){
                    if let Some((issued,authorized))=handled.response_attempt(){
                        assert(authorized.len()<=65519);
                        corresponding_record(cert.finished().worker().channel(),peer.local(),issued,authorized,accepted.response_wire().unwrap(),clear);
                    }
                }
            }
            let trace=Ghost(Some(accepted));
            (accepted.into_delivery(),trace)
        }
    };
    let service_ack=match handled.into_receipt(){
        Ok(wait)=>Some(wait.accept(ctx,receipt).is_ok()),Err(_)=>None,
    };
    Round{output,service_ack,request:emitted,service:source,client:local}
}
}
