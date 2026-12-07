// Public toy issuer and two typed packet ports. No platform or cryptographic claim.
use reached_packet_application::{
    packet_environment::{self as pe,arguments::Arguments,PacketPort},
    public_context::{Claim,Challenges,IssueEvent,Issuer,Status},
    reached_driver::{acquire,finish},reached_fixture::Public,retained_fixture::Agent,
};
use query_driver::{Address,Call,Input};
use vstd::seq::Seq;
use std::{cell::RefCell,rc::Rc};

type Log = Rc<RefCell<Vec<(Call,Address,u64)>>>;
struct Authority(bool);
impl Issuer for Authority{
    type Permit=Claim;
    // Metadata for ghost trait methods, which are absent from all executable call sites.
    fn activity(&self)->Seq<IssueEvent>{unreachable!("erased specification")}
    fn digest(_:Seq<u8>)->[u8;32]{unreachable!("erased specification")}
    fn authorized(_:Claim)->bool{unreachable!("erased specification")}
    fn statement(c:&Claim)->Claim{*c}
    fn issued(_:Claim,_:Seq<u8>)->bool{unreachable!("erased specification")}
    fn hash(_:&[u8])->[u8;32]{[8;32]}
    fn authorize(&mut self,c:&Claim)->Option<Claim>{self.0.then_some(*c)}
    fn issue(&mut self,c:Claim)->Option<Vec<u8>>{Some(c.challenge.to_vec())}
}
struct Port<const SIDE:u8>{log:Log,wrong:bool}
impl<const SIDE:u8> PacketPort for Port<SIDE>{
    type State=usize;
    fn state(&self)->usize{self.log.borrow().len()}
    fn invocations(&self)->Seq<pe::Wire>{unreachable!("erased specification")}
    fn game()->pe::PacketOracle<usize,u64>{unreachable!("erased specification")}
    fn invoke(&mut self,c:Call,address:Address,a:Arguments,w:u64)->Option<Vec<u8>>{
        let mut log=self.log.borrow_mut();log.push((c,address,w));
        match (c.channel,a){
            (Input::Start,Arguments::Unit)=>Some(vec![SIDE]),
            (Input::Context,Arguments::Unit)=>Some(vec![SIDE;32]),
            (Input::Prologue,Arguments::Prologue(_,challenge,offer))=>{
                assert_eq!(&offer[4..36],&[SIDE;32]);
                if self.wrong{return None;}
                let mut bytes=(challenge.len() as u32).to_be_bytes().to_vec();bytes.extend(challenge);
                bytes.extend((offer.len() as u32).to_be_bytes());bytes.extend(offer);Some(bytes)
            },
            (Input::ResponderFlight,Arguments::Peer(key,first))=>{assert_eq!(key,[0;32]);assert_eq!(first,[42]);Some(vec![SIDE])},
            _=>panic!("unexpected suffix channel"),
        }
    }
}
fn check<const SIDE:u8>(denied:bool,wrong:bool,permit:bool,flip:bool){
    let log=Rc::new(RefCell::new(Vec::new()));
    let port=Port::<SIDE>{log:log.clone(),wrong};
    let mut issuer=Authority(!denied);
    let (reached,status,_journal)=acquire::<u8,u8,_,_,Agent,Public>(
        1,1,&mut issuer,&mut Challenges::new(),port,vec![13,12,11,10],&[if permit{5}else{0};32],[[8;32];4],9,8);
    assert_eq!(matches!(&status,Status::Denied),denied);
    let ready=!denied && !wrong;
    assert_eq!(matches!(&status,Status::Ready(_)),ready);
    let open=ready && permit;
    let (vote,queue)=finish::<u8,u8,Agent,_>(reached,1,1,&[false],flip);
    assert_eq!(vote,flip^denied);
    let log=log.borrow();
    assert_eq!(queue.calls.len(),log.len());
    let expected=if denied{2}else if open{4}else{3};
    assert_eq!(log.len(),expected);
    for (j,(call,address,word)) in log.iter().enumerate(){
        assert_eq!(call.context,0);
        assert_eq!(call.session,0);
        assert_eq!(call,&queue.calls[j]);
        assert_eq!(*word,10+j as u64);
        assert_eq!(call.channel,[Input::Start,Input::Context,Input::Prologue,Input::ResponderFlight][j]);
        assert_eq!(*address,[Address::Root,Address::Context(1),Address::Context(1),Address::Session(1,1)][j]);
    }
}
fn main(){
    for flip in [false,true]{for (denied,wrong,permit) in [(false,false,true),(true,false,true),(false,true,true),(false,false,false)]{
        check::<3>(denied,wrong,permit,flip);check::<7>(denied,wrong,permit,flip);
    }}
    println!("16 same-context bootstrap and resume checks; first responder flight retained context, refusal, silence and closed ready handoffs stopped both orientations");
}
