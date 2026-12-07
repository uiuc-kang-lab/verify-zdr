// Compiled alongside the public-checkpoint and live-cancellation fixture.
use issued_inputs::{Adapter,Cursor,Fields,Submission};
use issued_outputs::{Issued,Packet,Private,ProtectedSink,RawPort,Replies,Reply,Setup,Status};
use public_external::{issue_model,ModelPeer};
use wire_origin::{Answer,Payload,Relay};
use confined_boundary::{offer,preimage,server};

struct HashProvider;
impl server::Primitives for HashProvider {
    type Handshake=nk::Handshake<TestAead>;
    type Private=Secret;
    fn sha256(bytes:&[u8])->[u8;32] {Sha256::digest(bytes)}
    fn generate(&mut self)->Option<(Secret,[u8;32])> {unreachable!()}
    fn build_responder(&mut self,_:Secret,_:&[u8;32],_:&[u8;32])->Option<Self::Handshake> {unreachable!()}
    fn evidence(&mut self,_:&[u8;32])->Option<Vec<u8>> {unreachable!()}
}
struct PublicGame {offer:Vec<u8>,protected:bool}
impl RawPort for PublicGame {
    fn exchange(&mut self,input:&Submission<'_>)->Option<Reply> {
        use query_driver::{Address,Input as Port};
        Some(match (input.port,input.address,input.fields) {
            (Port::Start,Address::Root,Fields::Unit)=>Reply::Start(Setup{
                hash_key:vec![7;32],profile:vec![9;32],anchor:vec![1;65],
            },Cursor::Genesis),
            (Port::Context,Address::Context(i),Fields::Issue(cursor,ch))=>{
                assert!(matches!((i,cursor),(1,Cursor::Genesis)|(2,Cursor::NextResponder(1))));
                Reply::Context(Cursor::NextResponder(i),Issued::Ready(frame(ch),frame(&self.offer)))
            }
            (Port::ResponderFlight,Address::Session(1,1),Fields::Peer(k,t))=>{
                assert_eq!(k,&[0x24;32]);assert_eq!(t,&[0x24;16]);
                let reply=Packet{point:[0x35;32],tag:vec![0x35;16],frame:frame(&[0x35;48])};
                let status=if self.protected {Status::Ok} else {Status::Leak([0x51;32],[0x62;32])};
                Reply::Second(reply,status)
            }
            _=>panic!("unexpected application query"),
        })
    }
}
struct Capture(Rc<RefCell<Vec<Private>>>);
impl ProtectedSink for Capture {fn retain(&mut self,entry:Private){self.0.borrow_mut().push(entry);}}

#[derive(Clone,Copy,PartialEq)]
enum ProfileCase { Good, WrongPolicy, WrongModel, WrongInput, WrongOutput, Epoch, Honest, Short, Failed }
fn model_ready<'m,'w>(model:&'m PublicModel<'w,Sha256>,expected:[u8;32],case:ProfileCase)->Option<ModelPeer<'m,'w,Sha256>> {
    use ProfileCase::*;
    let q=if case==WrongInput {16384} else {16392};
    let r=if case==WrongOutput {61439} else {61440};
    let mut policy=[[76;32],expected,[23;32],Sha256::digest(&preimage::configuration(q,r))];
    if case==WrongModel {policy[1][5]^=1;}
    let mut offered=policy;
    if case==WrongPolicy {offered[0][0]^=1;}
    let mut bytes=vec![0;offer::HEADER+1];
    assert!(offer::encode(&mut bytes,offer::Offer{
        key:[0x73;32],deployment:offered,max_request:q,max_response:r,evidence:&[9],
    }));
    let effects=Rc::new(RefCell::new(vec![]));
    let game=Replies::new(PublicGame{offer:bytes,protected:case==Honest},Capture(effects.clone()));
    let mut relay=Relay::new(Adapter::new(game),2,0);
    let (out,epoch)=issue_model::<HashProvider,_,_,_>(&mut relay,[14;32],&policy,model);
    assert!(matches!(out,Some((0,Answer::Ready(_)))));
    let epoch=if case==Epoch {issue_model::<HashProvider,_,_,_>(&mut relay,[15;32],&policy,model).1} else {epoch}?;
    let (out,_)=relay.traffic(0,Payload::Peer([0x24;48]),None).unwrap();
    if case==Honest {
        assert!(matches!(out,Answer::Protected(_)));
        assert!(matches!(&effects.borrow()[..],[Private::Boot(_)]));return None;
    }
    assert!(matches!(out,Answer::External(f) if f==[0x35;48]));
    let Some(Private::External(mut p))=effects.borrow_mut().pop() else {panic!()};
    let mut sent=Vec::new();
    for n in [4,18,30] {
        if n==30 && case==Short {break;}
        sent.extend_from_slice(p.advance(application_frame::Transfer::Progress(n)));
    }
    assert_eq!(sent,frame(&[0x35;48])[..sent.len()]);
    ModelPeer::connect(p.flush(case!=Failed)?,epoch)
}
