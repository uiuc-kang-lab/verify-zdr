// Linked to the verified entry points. The two applications use independently
// checked split keys. Only the measured registration can produce its grant.
use application_frame::Transfer as WriteCut;
use confined_boundary::{effects::measured_prelude::owned::Label,offer,preimage,server};
use confined_inference::scheduled_external_polls::Tape;
use issued_inputs::{Cursor,Fields,Submission};
use issued_outputs::{Issued,Packet,RawPort,Reply,Setup,Status};
use query_driver::{Address,Input as Port};
use run_custody::{Destination,Peer,Profile,Run,Writing};
use wire_origin::{Answer,Payload};
fn frame(b:&[u8])->Vec<u8>{[(b.len() as u32).to_be_bytes().as_slice(),b].concat()}

#[derive(Clone,Copy)]
enum Outcome { Release,Protected,Silent,Fault }
#[derive(Clone)]
struct Lane {
    challenge:[u8;32],offer:Vec<u8>,first:[u8;48],second:[u8;48],rx:u8,tx:u8,mode:Outcome,
}
struct PortGame(Vec<Lane>);
impl RawPort for PortGame {
    fn exchange(&mut self,input:&Submission<'_>)->Option<Reply>{
        Some(match (input.port,input.address,input.fields) {
            (Port::Start,Address::Root,Fields::Unit)=>Reply::Start(Setup{
                hash_key:vec![7;32],profile:vec![9;32],anchor:vec![1;65],
            },Cursor::Genesis),
            (Port::Context,Address::Context(i),Fields::Issue(cursor,ch))=>{
                let lane=&self.0[i as usize-1];
                assert_eq!(cursor,if i==1 {Cursor::Genesis}else{Cursor::NextResponder(i-1)});
                assert_eq!(ch,&lane.challenge);
                Reply::Context(Cursor::NextResponder(i),Issued::Ready(frame(ch),lane.offer.clone()))
            }
            (Port::ResponderFlight,Address::Session(i,1),Fields::Peer(k,t))=>{
                let lane=&self.0[i as usize-1];
                assert_eq!([k,t].concat(),lane.first);
                let mut packet=Packet{point:lane.second[..32].try_into().unwrap(),tag:lane.second[32..].to_vec(),
                                      frame:frame(&lane.second)};
                let status=match lane.mode {
                    Outcome::Silent=>return None,
                    Outcome::Fault=>{packet.frame[0]=1;Status::Ok},
                    Outcome::Protected=>Status::Ok,
                    Outcome::Release=>Status::Leak([lane.rx;32],[lane.tx;32]),
                };
                Reply::Second(packet,status)
            }
            _=>panic!("unexpected game call"),
        })
    }
}

type Selected<'m,'w>=Profile<'m,'w,HashProvider,Sha256>;
type Running<'m,'w>=Run<PortGame,Selected<'m,'w>>;
fn policy(sha:[u8;32],q:u32,r:u32)->[[u8;32];4] {
    [[0x44;32],sha,[0x63;32],Sha256::digest(&preimage::configuration(q,r))]
}
fn public_lane(d:[[u8;32];4])->Lane{
    let mut b=vec![0;offer::HEADER+1];
    assert!(offer::encode(&mut b,offer::Offer{
        key:[0x73;32],deployment:d,max_request:16392,max_response:61440,evidence:&[9],
    }));
    Lane{challenge:[0x23;32],offer:frame(&b),first:[0x24;48],second:[0x35;48],rx:0x71,tx:0x82,mode:Outcome::Release}
}
fn take_writer<'m,'w>(run:&mut Running<'m,'w>,id:usize,lane:&Lane)->Writing<Selected<'m,'w>>{
    let (out,w)=run.traffic(id,Payload::Peer(lane.first),None);
    assert!(matches!(out,Some((Answer::External(f),_)) if f==lane.second));
    w.unwrap()
}
fn advance(w:&mut Writing<Selected<'_,'_>>,expected:&[u8],n:usize){
    let mut cursor=0;
    while cursor<n {
        let pending=w.pending();
        assert!(!pending.is_empty());
        assert_eq!(pending,&expected[cursor..cursor+pending.len()]);
        let step=(n-cursor).min(pending.len());
        assert_eq!(w.advance(WriteCut::Progress(step)),&expected[cursor..cursor+step]);
        cursor+=step;
    }
}
fn issue(run:&mut Running<'_,'_>,id:usize,lane:&Lane){
    assert!(matches!(run.issue(lane.challenge),Some((i,Answer::Ready(b))) if i==id && b==lane.offer[4..]));
}

struct Buffers{cache:Vec<u32>,template:Vec<u8>,prompt:Vec<u32>,generated:Vec<u32>,scratch:Vec<u32>,normalized:Vec<u8>,logits:Vec<f32>}
impl Buffers{
    fn new()->Self{Self{cache:vec![0;28*2048*2048],template:vec![0;32768],prompt:vec![0;4096],generated:vec![0;256],
        scratch:vec![0;32768],normalized:vec![0;32768],logits:vec![0.0;qwen3::VOCAB]}}
}
fn check_model(mut peer:public_external::ModelPeer<'_,'_,Sha256>,lane:&Lane,b:&mut Buffers,polls:&[bool]){
    let request=[&[1][..],b"local-id",b"ZNR1",&1u32.to_be_bytes(),b"hello",&[0xa1;16]].concat();
    let wire=frame(&request);
    let mut pos=0;
    while let ReadStatus::Need(n)=peer.read_status(){
        let n=n.min(7);
        assert!(peer.read(Transfer::Progress(&wire[pos..pos+n])));
        pos+=n;
    }
    assert_eq!(pos,wire.len());
    let buffers=text::Buffers{template:&mut b.template,prompt_tokens:&mut b.prompt,generated_tokens:&mut b.generated,
        tokenizer_scratch:&mut b.scratch,normalized:&mut b.normalized,logits:&mut b.logits};
    let release=peer.answer(TestAead{rx:lane.rx,tx:lane.tx},&mut b.cache,buffers,Tape::new(polls)).unwrap();
    let mut writer=release.into_writer();
    let mut sent=Vec::new();
    while writer.status()==WriteStatus::Pending{
        let n=writer.pending().len().min(7);
        sent.extend_from_slice(writer.advance(Transfer::Progress(n)));
    }
    let sealed=[b"\x02local-id\x02".as_slice(),&[0xb2;16]].concat();
    assert_eq!(sent,frame(&sealed));
    let mut receipt=writer.finish(true).unwrap();
    for part in [&32u32.to_be_bytes()[..],&Sha256::digest(&sealed)] {
        assert!(receipt.read(Transfer::Progress(part)));
    }
    assert!(receipt.accept::<Sha256>());
}

fn mixed(model:&PublicModel<Sha256>,d:[[u8;32];4],b:&mut Buffers){
    let (first,grant,request)=enrolled::connection(d,16392,61440);
    let second=public_lane(d);
    let third=public_lane(d);
    let mut run=Run::new(PortGame(vec![first.clone(),second.clone(),third.clone()]),Selected::new(d,model),3,1);
    issue(&mut run,0,&first);
    issue(&mut run,1,&second);
    assert_eq!(run.enroll(0),Some(0));
    let mut public=take_writer(&mut run,1,&second);
    let wire=frame(&second.second);
    assert!(public.advance(WriteCut::Interrupted).is_empty());
    advance(&mut public,&wire,3);
    let mut registered=take_writer(&mut run,0,&first);
    issue(&mut run,2,&third);
    assert!(run.issue(third.challenge).is_none());
    assert!(matches!(run.traffic(1,Payload::Peer(second.first),None),(None,None)));
    let registered_wire=frame(&first.second);
    advance(&mut registered,&registered_wire,2);
    advance(&mut public,&wire[3..],49);
    let Some(Peer::PublicModel(peer))=public.flush(true,Destination::PublicModel) else {panic!()};
    check_model(peer,&second,b,&[false,false,true]);
    advance(&mut registered,&registered_wire[2..],50);
    let Some(Peer::Registered(owner))=registered.flush(true,Destination::Registered(Label{client:1,attempt:0})) else {panic!()};
    enrolled::check(owner,grant,&request,true);
}

fn overlapping_runs(model:&PublicModel<Sha256>,d:[[u8;32];4],b:&mut Buffers){
    let a=public_lane(d);
    let mut z=a.clone();
    z.rx=0x16;z.tx=0x27;
    let mut x=Run::new(PortGame(vec![a.clone()]),Selected::new(d,model),1,0);
    let mut y=Run::new(PortGame(vec![z.clone()]),Selected::new(d,model),1,0);
    issue(&mut x,0,&a);
    issue(&mut y,0,&z);
    let mut wx=take_writer(&mut x,0,&a);
    let mut wy=take_writer(&mut y,0,&z);
    let wire=frame(&a.second);
    advance(&mut wx,&wire,1);
    advance(&mut wy,&wire,52);
    let Some(Peer::PublicModel(py))=wy.flush(true,Destination::PublicModel) else {panic!()};
    advance(&mut wx,&wire[1..],51);
    let Some(Peer::PublicModel(px))=wx.flush(true,Destination::PublicModel) else {panic!()};
    check_model(py,&z,b,&[true]);
    check_model(px,&a,b,&[true]);
}

#[derive(Clone,Copy,PartialEq)]
enum Cut { Policy,Config,Short,Failed,Protected,Silent,Fault }
fn cuts(model:&PublicModel<Sha256>,d:[[u8;32];4]){
    for cut in [Cut::Policy,Cut::Config,Cut::Short,Cut::Failed,Cut::Protected,Cut::Silent,Cut::Fault]{
        let mut offered=d;
        if cut==Cut::Policy {offered[0][0]^=1;}
        if cut==Cut::Config {offered[3][0]^=1;}
        let mut lane=public_lane(offered);
        lane.mode=match cut {Cut::Protected=>Outcome::Protected,Cut::Silent=>Outcome::Silent,Cut::Fault=>Outcome::Fault,_=>Outcome::Release};
        let mut run=Run::new(PortGame(vec![lane.clone(),lane.clone()]),Selected::new(d,model),2,0);
        issue(&mut run,0,&lane);
        let (answer,writer)=run.traffic(0,Payload::Peer(lane.first),None);
        match cut {
            Cut::Protected=>{assert!(matches!(answer,Some((Answer::Protected(f),_)) if f==lane.second));assert!(writer.is_none());}
            Cut::Silent=>{assert!(matches!(answer,Some((Answer::Quiet,_))));assert!(writer.is_none());}
            Cut::Fault=>{assert!(matches!(answer,Some((Answer::Fault,_))));assert!(writer.is_none());assert!(run.issue(lane.challenge).is_none());}
            _=>{
                assert!(matches!(answer,Some((Answer::External(f),_)) if f==lane.second));
                let mut w=writer.unwrap();
                advance(&mut w,&frame(&lane.second),if cut==Cut::Short{51}else{52});
                assert!(w.flush(cut!=Cut::Failed,Destination::PublicModel).is_none());
            }
        }
    }
}
fn standard(model:&PublicModel<Sha256>,d:[[u8;32];4]){
    for client in [0,1] {
        let (lane,grant,request)=enrolled::connection(policy(d[1],64,64),64,64);
        let mut run=Run::new(PortGame(vec![lane.clone()]),Selected::new(d,model),1,0);
        issue(&mut run,0,&lane);
        let mut w=take_writer(&mut run,0,&lane);
        advance(&mut w,&frame(&lane.second),52);
        let Some(Peer::Registered(p))=w.flush(true,Destination::Registered(Label{client,attempt:0})) else {panic!()};
        enrolled::check(p,grant,&request,client==1);
    }
}
fn main(){
    let weights=std::fs::read(std::env::args_os().nth(1).unwrap()).unwrap();
    let sha=from_hex(&std::env::args().nth(2).unwrap());
    let model=PublicModel::<Sha256>::checked(&weights,sha).unwrap();
    let d=policy(sha,16392,61440);
    let mut b=Buffers::new();
    mixed(&model,d,&mut b);
    overlapping_runs(&model,d,&mut b);
    cuts(&model,d);
    standard(&model,d);
    println!("mixed registered and model replies, two concurrent runs, seven refusal, fault and flush cases");
}
