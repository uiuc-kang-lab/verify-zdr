// Ordinary in-process toy challenger. The native fixture's spec methods are erased.
use typed_setup_reply::{
    public_context::{self as pc,Challenges,Claim,Issuer,Journal,Mode,Status},
    packet_environment::{self as pe,arguments::{Arguments,Buffers},PacketPort},
    packet_reduction::Sealed,
    typed_setup_reply::{self as typed,Adapter,Decoded,Game,GameReply,PublicPort,Reply,TrafficReply,TrafficStatus},
};
use query_driver::{Address,Call,Input};
use vstd::seq::Seq;

fn frame(body:&[u8])->Vec<u8>{
    let mut wire=(body.len() as u32).to_be_bytes().to_vec();wire.extend_from_slice(body);wire
}
#[derive(Copy,Clone,Debug,PartialEq)]
enum Modeled {Echo,Swap,Substitute,Silent}
struct Toy{fault:Modeled,log:Vec<(Call,u64)>}
impl PublicPort for Toy{
    type State=u64;
    fn state(&self)->u64{self.log.len() as u64}
    fn invocations(&self)->Seq<pe::Wire>{unreachable!("erased specification")}
    fn game()->Game<u64>{unreachable!("erased specification")}
    fn channel(_:u64,_:pe::Wire,_:u64){unreachable!("erased proof")}
    fn invoke(&mut self,call:Call,address:Address,args:Arguments,coin:u64)->Option<GameReply>{
        self.log.push((call,coin));
        match (call.channel,args) {
            (Input::Start,Arguments::Unit)=>{assert_eq!(address,Address::Root);Some(GameReply::Start(vec![]))}
            (Input::Context,Arguments::Unit)=>{assert_eq!(address,Address::Context(call.context as u128+1));Some(GameReply::Context(vec![11+call.context as u8;32]))}
            (Input::Prologue,Arguments::Prologue(binding,challenge,offer))=>{
                assert_eq!(address,Address::Context(call.context as u128+1));assert_eq!(binding,vec![8;32]);
                assert_eq!(&offer[4..36],&vec![11+call.context as u8;32]);
                let left=frame(&challenge);let right=frame(&offer);
                match self.fault{
                    Modeled::Echo=>Some(GameReply::Ready(left,right)),
                    Modeled::Swap=>Some(GameReply::Ready(right,left)),
                    Modeled::Substitute=>Some(GameReply::Ready(frame(&[0xa5;32]),right)),
                    Modeled::Silent=>None,
                }
            }
            (Input::InitiatorFirst,Arguments::Unit)=>Some(GameReply::Traffic(TrafficReply::InitiatorFirst(vec![1],vec![2],vec![3]))),
            (Input::InitiatorFinish,Arguments::Peer(..))=>Some(GameReply::Traffic(TrafficReply::InitiatorFinish(TrafficStatus::Ok))),
            (Input::ResponderFlight,Arguments::Peer(..))=>Some(GameReply::Traffic(TrafficReply::ResponderFlight(
                vec![4],vec![],TrafficStatus::Leak(vec![5],vec![6]),vec![7]))),
            (Input::InitiatorSend,Arguments::Send(..))=>Some(GameReply::Traffic(TrafficReply::InitiatorSend(vec![8],vec![9],vec![10]))),
            (Input::ResponderSend,Arguments::Send(..))=>Some(GameReply::Traffic(TrafficReply::ResponderSend(vec![11],vec![12],vec![13]))),
            (Input::InitiatorReceive,Arguments::Receive(..))=>Some(GameReply::Traffic(TrafficReply::InitiatorReceipt(vec![14]))),
            (Input::ResponderReceive,Arguments::Receive(..))=>None,
            _=>panic!("unexpected arguments at port"),
        }
    }
}
struct Authority;
impl Issuer for Authority{
    type Permit=Claim;
    fn activity(&self)->Seq<pc::IssueEvent>{unreachable!("erased specification")}
    fn digest(_:Seq<u8>)->[u8;32]{unreachable!("erased specification")}
    fn authorized(_:Claim)->bool{unreachable!("erased specification")}
    fn statement(claim:&Claim)->Claim{*claim}
    fn issued(_:Claim,_:Seq<u8>)->bool{unreachable!("erased specification")}
    fn hash(_:&[u8])->[u8;32]{[8;32]}
    fn authorize(&mut self,claim:&Claim)->Option<Claim>{Some(*claim)}
    fn issue(&mut self,_:Claim)->Option<Vec<u8>>{Some(vec![1,2,3])}
}
fn setup(fault:Modeled){
    let mut issuer=Authority;let mut challenges=Challenges::new();let(mut d,mut q)=pe::start(2,2);
    let mut sealed=Sealed::new(Adapter{inner:Toy{fault,log:vec![]}},vec![2,3,5,7,11,13]);
    let steps=if fault==Modeled::Echo{2}else{1};
    for id in 0..steps {
        let mode=if id==0{Mode::Fresh}else{Mode::Next};
        let mut j=Journal::begin(&d,&q,&sealed);
        let challenge=[19+id as u8;32];
        let out=pc::bootstrap_from(&mut issuer,&mut challenges,&mut d,&mut q,&mut sealed,&mut j,
            &challenge,[[8;32];4],90,91,mode);
        let offered=match (fault,out){
            (Modeled::Echo,Status::Ready(o))|(Modeled::Swap|Modeled::Substitute,Status::MalformedReady(o))|
            (Modeled::Silent,Status::PrologueSilent(o))=>o,
            _=>panic!("wrong bootstrap result"),
        };
        assert_eq!(offered.claim.context,id);
        let mut last=j.history.packets.pop().unwrap();
        assert_eq!(last.call.channel,Input::Prologue);
        match typed::deserialize(last.call.channel,last.reply.take()) {
            Decoded::Silent=>assert_eq!(fault,Modeled::Silent),
            Decoded::Present(Reply::Ready(a,b))=>{
                let expected_left=frame(&challenge);let expected_right=frame(&offered.bytes);
                match fault{
                    Modeled::Echo=>assert_eq!((a,b),(expected_left,expected_right)),
                    Modeled::Swap=>assert_eq!((a,b),(expected_right,expected_left)),
                    Modeled::Substitute=>assert_eq!((a,b),(frame(&[0xa5;32]),expected_right)),
                    Modeled::Silent=>panic!("unexpected bytes")
                }
            }
            _=>panic!("unrecoverable typed public output")
        }
    }
    let (adapter,words)=sealed.into_parts();
    let log=adapter.inner.log;
    let coins:Vec<u64>=log.iter().map(|(_,word)|*word).collect();
    assert_eq!(coins,if steps==2{vec![13,11,7,5,3]}else{vec![13,11,7]});
    assert_eq!(words,if steps==2{vec![2]}else{vec![2,3,5]});
    assert_eq!(q.calls,log.iter().map(|(c,_)|*c).collect::<Vec<_>>());
    println!("bootstrap {fault:?} contexts={steps} calls={}",log.len());
}
fn traffic(){
    let mut port=Adapter{inner:Toy{fault:Modeled::Echo,log:vec![]}};
    let examples=[
        (Input::InitiatorFirst,Some(vec![vec![1],vec![2],vec![3]])),
        (Input::InitiatorFinish,Some(vec![vec![0]])),
        (Input::ResponderFlight,Some(vec![vec![4],vec![],vec![1],vec![5],vec![6],vec![7]])),
        (Input::InitiatorSend,Some(vec![vec![8],vec![9],vec![10]])),
        (Input::ResponderSend,Some(vec![vec![11],vec![12],vec![13]])),
        (Input::InitiatorReceive,Some(vec![vec![14]])),(Input::ResponderReceive,None),
    ];
    for (i,(ch,expected)) in examples.into_iter().enumerate(){
        let call=Call{channel:ch,context:0,session:0};
        let args=Buffers{key:[9;32],first:vec![4],second:vec![],third:vec![],original:true,counter:9}.select(ch);
        let wire=port.invoke(call,call.address(),args,17+i as u64);
        match (typed::deserialize(ch,wire),expected){
            (Decoded::Silent,None)=>{},
            (Decoded::Present(Reply::Traffic(fs)),Some(want))=>assert_eq!(fs,want),
            _=>panic!("lost traffic reply on {ch:?}")
        }
        assert_eq!(port.inner.log.last().unwrap(),&(call,17+i as u64));
    }
    assert_eq!(port.inner.log.len(),7);println!("forwarded all seven traffic channels including silent receive");
}
fn main(){
    traffic();
    for fault in [Modeled::Echo,Modeled::Swap,Modeled::Substitute,Modeled::Silent]{setup(fault);}
    let sizes=[0usize,1,32,255,256,176+16384];let mut count=0;
    for n in sizes{for m in sizes{
        let a=frame(&vec![0x52;n]);let b=frame(&vec![0x93;m]);
        let mut wire=a.clone();wire.extend_from_slice(&b);
        assert_eq!(typed::split(&wire),Some(a.len()));
        let joined=typed::serialize(Input::Prologue,Reply::Ready(a.clone(),b.clone()));
        assert_eq!(wire,joined);
        match typed::deserialize(Input::Prologue,Some(joined)){
            Decoded::Present(Reply::Ready(x,y))=>assert_eq!((a,b),(x,y)),_=>panic!("valid pair rejected")
        }
        wire.push(8);assert_eq!(typed::split(&wire),None);wire.truncate(wire.len()-2);assert_eq!(typed::split(&wire),None);
        count+=1;
    }}
    for w in [vec![],vec![0,1],vec![0,0,0,0],vec![255;8],vec![0,0,0,3,7,8],vec![0,0,0,0,0,0,0,1]]{
        assert!(matches!(typed::deserialize(Input::Prologue,Some(w)),Decoded::Invalid));
    }
    assert!(matches!(typed::deserialize(Input::Prologue,None),Decoded::Silent));
    assert!(matches!(typed::deserialize(Input::Start,Some(vec![])),Decoded::Present(Reply::Start(_))));
    // Same concatenation of payloads; field boundaries, channel and constructors distinguish them.
    let tests=vec![vec![],vec![vec![]],vec![vec![],vec![1,2]],vec![vec![1],vec![2]],vec![vec![1,2],vec![]],
        vec![vec![6],vec![7],vec![0],vec![8]],vec![vec![6],vec![7],vec![1],vec![],vec![],vec![8]]];
    match GameReply::Traffic(TrafficReply::ResponderFlight(vec![6],vec![7],TrafficStatus::Leak(vec![],vec![]),vec![8])).lower(){
        Reply::Traffic(fields)=>assert_eq!(fields,tests[6]),_=>panic!("wrong traffic projection")
    }
    let mut seen=std::collections::HashSet::new();
    for fs in &tests{
        let wire=typed::serialize(Input::ResponderFlight,Reply::Traffic(fs.clone()));assert!(seen.insert(wire.clone()));
        match typed::deserialize(Input::ResponderFlight,Some(wire)){
            Decoded::Present(Reply::Traffic(got))=>assert_eq!(&got,fs),_=>panic!("tuple lost")
        }
    }
    assert!(matches!(typed::deserialize(Input::ResponderFlight,Some(vec![0,0,0,6,1,2])),Decoded::Invalid));
    println!("decoded {count} frame pairs and {} distinct traffic tuples",tests.len());
}
