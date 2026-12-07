// Selected real-response correspondence for a scheduler's actual application port tape.
use confined_boundary::source_transport_handoff::exchange::Delivery;
#[cfg(verus_keep_ghost)]
use confined_boundary::source_transport_handoff::primitive_laws;
use confined_boundary::noise_nk::{Primitives as RecordPrimitives,Secret as RecordSecret};
#[cfg(verus_keep_ghost)]
use first::flight_history::{port_view,InputView,OutputView};
verus! {
pub struct RealRecordCertificate { witness:Ghost<Delivery> }
impl RealRecordCertificate {
    pub closed spec fn delivery(&self)->Delivery {self.witness@}
}

fn record_bytes(a:&[u8],b:&[u8])->(same:bool) ensures same==(a@==b@) {
    if a.len()!=b.len(){return false;}
    let mut i=0;
    while i<a.len() invariant i<=a.len(), a.len()==b.len(), forall|j:int|0<=j<i ==> #[trigger] a@[j]==b@[j],
        decreases a.len()-i,
    {if a[i]!=b[i]{return false;} i+=1;}
    assert(a@ =~= b@); true
}

pub open spec fn real_send(row:(Call,In,Out), a:usize,c:usize,q:bool,plain:Seq<u8>,wire:Seq<u8>)->bool {
    port_view(row)==(if q {Call{channel:Input::InitiatorSend,context:c,session:a}} else {Call{channel:Input::ResponderSend,context:c,session:0}},
        if q {InputView::Request(plain,false)} else {InputView::Response(plain,false)}, OutputView::Cipher(wire))
}
fn send_matches(row:&(Call,In,Out),a:usize,c:usize,q:bool,plain:&[u8],wire:&[u8])->(ok:bool)
    ensures ok==real_send(*row,a,c,q,plain@,wire@),
{
    reveal(real_send); reveal(port_view); reveal(first::flight_history::input_view); reveal(first::flight_history::output_view);
    let (call,input,output)=row;
    let Out::Ciphertext(cipher)=output else{return false;};
    if !record_bytes(cipher,wire) {return false;}
    if q {
        let In::Request(v,false)=input else{return false;};
        call.context==c && call.session==a && matches!(call.channel,Input::InitiatorSend) && record_bytes(v,plain)
    } else {
        let In::Response(v,false)=input else{return false;};
        call.context==c && call.session==0 && matches!(call.channel,Input::ResponderSend) && record_bytes(v,plain)
    }
}

pub open spec fn real_receive(row:(Call,In,Out),a:usize,c:usize,q:bool,wire:Seq<u8>,hash:Seq<u8>)->bool {
    port_view(row)==(if q {Call{channel:Input::ResponderReceive,context:c,session:0}} else {Call{channel:Input::InitiatorReceive,context:c,session:a}},
        if q {InputView::RequestWire(wire)} else {InputView::ResponseWire(wire)}, if q {OutputView::Silent} else {OutputView::Digest(hash)})
}
fn receive_matches(row:&(Call,In,Out),a:usize,c:usize,q:bool,wire:&[u8],hash:&[u8;32])->(ok:bool)
    ensures ok==real_receive(*row,a,c,q,wire@,hash@),
{
    reveal(real_receive); reveal(port_view); reveal(first::flight_history::input_view); reveal(first::flight_history::output_view);
    let (call,input,output)=row;
    if q {
        let In::ReceiveRequest(v)=input else{return false;};
        call.context==c && call.session==0 && matches!(call.channel,Input::ResponderReceive) && matches!(output,Out::Silent) && record_bytes(v,wire)
    } else {
        let In::ReceiveResponse(v)=input else{return false;};
        let Out::Receipt(d)=output else{return false;};
        call.context==c && call.session==a && matches!(call.channel,Input::InitiatorReceive) && record_bytes(d,hash) && record_bytes(v,wire)
    }
}

pub open spec fn real_rows<H:Digest>(xs:Seq<(Call,In,Out)>,i:[usize;4],a:usize,c:usize,
    request:Seq<u8>,d:Delivery)->bool {
    &&& i[0]<i[1]<i[2]<i[3]<xs.len()
    &&& real_send(xs[i[0] as int],a,c,true,request,d.request_cipher@)
    &&& real_receive(xs[i[1] as int],a,c,true,d.request_cipher@,H::hash(d.response_cipher@))
    &&& real_send(xs[i[2] as int],a,c,false,d.plaintext@,d.response_cipher@)
    &&& real_receive(xs[i[3] as int],a,c,false,d.response_cipher@,H::hash(d.response_cipher@))
}

// A complete executable test for arbitrary increasing indices, including unrelated intervening calls.
fn match_addressed_rows<G:TrafficOracle,B:PublicProjection,H:Digest>(s:&Scheduler<G,B,H>,i:[usize;4],
    a:usize,c:usize,request:&[u8],d:&Delivery,hash:&[u8;32])->(ok:bool) where G::Reply:SecondReply,
    requires s.valid(),hash@==H::hash(d.response_cipher@),
    ensures ok==real_rows::<H>(s.applications(),i,a,c,request@,*d),
{
    if !(i[0]<i[1] && i[1]<i[2] && i[2]<i[3]) {return false;}
    let Some(sent_q)=s.sessions.record_at(i[0]) else{return false;};
    let Some(recv_q)=s.sessions.record_at(i[1]) else{return false;};
    let Some(sent_r)=s.sessions.record_at(i[2]) else{return false;};
    let Some(recv_r)=s.sessions.record_at(i[3]) else{return false;};
    send_matches(sent_q,a,c,true,request,&d.request_cipher) && receive_matches(recv_q,a,c,true,&d.request_cipher,hash)
        && send_matches(sent_r,a,c,false,&d.plaintext,&d.response_cipher) && receive_matches(recv_r,a,c,false,&d.response_cipher,hash)
}

/// The inert result carries the cryptographic and authorization witness only in proof mode.
/// Failed preflight checks preserve the pool. Once replay begins the selected pair is spent.
pub fn qualify_real_records<G:TrafficOracle,B:PublicProjection,H:Digest,X:RecordPrimitives,A:Handler>(
    s:&Scheduler<G,B,H>,pool:&mut ResidentPool<X>,a:usize,c:usize,i:[usize;4],id:&[u8;8],body:&[u8],
    handler:&mut A,maximum:usize,hasher:&mut X,
)->(cert:Option<RealRecordCertificate>) where G::Reply:SecondReply,
    requires s.valid(),old(pool).valid(),old(handler).ready(),primitive_laws::<X>(),
    ensures final(pool).valid(),final(handler).ready(),
        cert matches Some(v) ==> {
            let d=v.delivery(); let request=seq![1u8]+id@+body@;
            &&& real_rows::<H>(s.applications(),i,a,c,request,d)
            &&& d.counters@ == [1u64,1u64,1u64,1u64]
            &&& H::hash(d.response_cipher@)==X::sha(d.response_cipher@)
            &&& s.protected_context(a)==c && a<old(pool).rows().len()
            &&& final(pool).rows()==old(pool).rows().update(a as int,Resident::Closed)
            &&& old(pool).rows()[a as int] matches Resident::Application(pair) && {
                let client=pair.client();let server=pair.server();
                &&& s.joins(a,c,client.transcript()) && confined_boundary::handshake::matching(client,server)
                &&& client.send_key()==server.receive_key() && server.send_key()==client.receive_key()
                &&& client.send_counter()==0 && client.receive_counter()==0 && server.send_counter()==0 && server.receive_counter()==0
                &&& d.request_cipher@==X::seal_model(client.send_key(),0,Seq::empty(),request)
                &&& server.incoming(d.request_cipher@)==Some(request)
                &&& d.response_cipher@==X::seal_model(server.send_key(),0,Seq::empty(),d.plaintext@)
                &&& client.incoming(d.response_cipher@)==Some(d.plaintext@)
            }
            &&& records::response_valid(d.plaintext@,id@,maximum) && d.status==d.plaintext@[9]
            &&& exists|produced:Seq<u8>,completion:confined_boundary::Completion|
                final(handler).calls()==old(handler).calls().push((body@,produced,completion))
                && old(handler).allowed(body@,produced,completion)
                && composition::response_for(request,produced,completion,d.plaintext@,maximum)
        },
{
    if body.len()>application_frame::REQUEST_BODY || maximum>application_frame::RESPONSE_BODY
        || !(i[0]<i[1] && i[1]<i[2] && i[2]<i[3]) || s.sessions.registered_context(a)!=Some(c){return None;}
    if s.sessions.record_at(i[3]).is_none(){return None;}
    let pair=pool.fresh_ref(a)?;
    let (client,server)=pair.borrow_channels();
    if !s.joins_endpoints(a,c,client,server){return None;}
    let pair=pool.take_ready(a).unwrap();
    proof { pair.real_initial(); }
    let Ok(d)=pair.exchange(handler,id,body,maximum) else{return None;};
    let mut request=Vec::new();request.push(1);request.extend_from_slice(id);request.extend_from_slice(body);
    let hash=H::digest(&d.response_cipher);
    let empty:[u8;0]=[]; assert(empty@+d.response_cipher@ =~= d.response_cipher@);
    let native_hash=hasher.hash(&empty,&d.response_cipher);
    if !record_bytes(&hash,native_hash.bytes()){return None;}
    if !match_addressed_rows(s,i,a,c,&request,&d,&hash){return None;}
    assert(request@ =~= seq![1u8]+id@+body@);
    Some(RealRecordCertificate{witness:Ghost(d)})
}
}
