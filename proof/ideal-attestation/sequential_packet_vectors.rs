// Ordinary typed calls against two toy challengers. No service network or platform issuer.
use reached_packet_application::{
    multi_context::{Attempt,End,KeyPolicy,Policy,PublicAttempt,Request},
    packet_environment::{self as pe,arguments::Arguments,PacketPort},
    public_context::{Claim,Challenges,IssueEvent,Issuer,Status},
    retained_fixture::Agent,
    sequential_driver::{acquire,finish},
    sequential_fixture::Public,
};
use query_driver::{Address,Call,Input};
use vstd::seq::Seq;
use std::{cell::RefCell,rc::Rc};

struct Script { stop_at:usize, repeat:bool }
impl Policy for Script {
    fn choose(&self,_:Seq<PublicAttempt>)->Option<Request>{unreachable!("erased policy specification")}
    fn decide(&self,past:&[Attempt])->Option<Request> {
        if past.len()==self.stop_at {return None}
        let byte=match past.last(){
            None=>9,
            Some(Attempt{status:Status::Ready(offer),..})=>if self.repeat {9} else {offer.claim.key[0]},
            _=>panic!("public policy received a terminal attempt"),
        };
        Some(Request{challenge:vec![byte;32],deployment:[[8;32];4],request:9,response:8})
    }
}

struct Authority { deny_second:bool }
impl Issuer for Authority {
    type Permit=Claim;
    fn activity(&self)->Seq<IssueEvent>{unreachable!("erased specification")}
    fn digest(_:Seq<u8>)->[u8;32]{unreachable!("erased specification")}
    fn authorized(_:Claim)->bool{unreachable!("erased specification")}
    fn statement(c:&Claim)->Claim{*c}
    fn issued(_:Claim,_:Seq<u8>)->bool{unreachable!("erased specification")}
    fn hash(_:&[u8])->[u8;32]{[8;32]}
    fn authorize(&mut self,c:&Claim)->Option<Claim>{(!(self.deny_second && c.context==1)).then_some(*c)}
    fn issue(&mut self,c:Claim)->Option<Vec<u8>>{Some(c.challenge.to_vec())}
}

type Log=Rc<RefCell<Vec<(Call,Address,u64)>>>;
struct Port<const SIDE:u8>{log:Log,silent_second:bool}
impl<const SIDE:u8> PacketPort for Port<SIDE>{
    type State=usize;
    fn state(&self)->usize{self.log.borrow().len()}
    fn invocations(&self)->Seq<pe::Wire>{unreachable!("erased specification")}
    fn game()->pe::PacketOracle<usize,u64>{unreachable!("erased specification")}
    fn invoke(&mut self,c:Call,address:Address,arguments:Arguments,word:u64)->Option<Vec<u8>>{
        self.log.borrow_mut().push((c,address,word));
        match (c.channel,arguments){
            (Input::Start,Arguments::Unit)=>Some(vec![SIDE]),
            (Input::Context,Arguments::Unit)=>Some(vec![SIDE+c.context as u8;32]),
            (Input::Prologue,Arguments::Prologue(_,challenge,offer))=>{
                assert_eq!(&offer[4..36],&[SIDE+c.context as u8;32]);
                if self.silent_second && c.context==1{return None}
                let mut bytes=(challenge.len() as u32).to_be_bytes().to_vec();
                bytes.extend(challenge);bytes.extend((offer.len() as u32).to_be_bytes());bytes.extend(offer);Some(bytes)
            },
            (Input::ResponderFlight,Arguments::Peer(key,first))=>{
                assert_eq!(key,[0;32]);assert_eq!(first,[42]);Some(vec![SIDE])
            },
            _=>panic!("unexpected packet channel"),
        }
    }
}

fn check<const SIDE:u8>(case:usize,flip:bool){
    let limit=[2,3,3,3,0,3][case];
    let stop_at=[3,2,3,3,3,0][case];
    let policy=Script{stop_at,repeat:case==0};
    let log=Rc::new(RefCell::new(Vec::new()));
    let port=Port::<SIDE>{log:log.clone(),silent_second:case==3};
    let mut issuer=Authority{deny_second:case==2};
    let words:Vec<u64>=(10..19).rev().collect();
    let (reached,transcript)=acquire::<u16,u8,Agent,_,_,_,Public>(
        3,1,&policy,limit,&mut issuer,&mut Challenges::new(),port,words);
    let expected=match case {0|4=>End::Limit,2|3=>End::Terminal,_=>End::Policy};
    assert_eq!(transcript.end,expected);
    let attempts=&transcript.attempts;
    assert_eq!(attempts.len(),if case>=4{0}else{2});
    if attempts.len()==2 {
        assert!(matches!(attempts[0].status,Status::Ready(_)));
        assert_eq!(attempts[1].request.challenge,vec![if case==0 {9} else {SIDE};32]);
        match case {2=>assert!(matches!(attempts[1].status,Status::Denied)),
            3=>assert!(matches!(attempts[1].status,Status::PrologueSilent(_))),
            _=>assert!(matches!(attempts[1].status,Status::Ready(_)))}
    }
    let (vote,queue)=finish::<u16,u8,Agent,_>(reached,1,1,&[false],flip);
    assert_eq!(vote,flip^(expected==End::Terminal));
    let mut expected_calls=vec![];
    if !attempts.is_empty(){
        expected_calls.extend([(Input::Start,0,Address::Root),(Input::Context,0,Address::Context(1)),
            (Input::Prologue,0,Address::Context(1)),(Input::Context,1,Address::Context(2))]);
        if case!=2 { expected_calls.push((Input::Prologue,1,Address::Context(2))) }
        if case==0 { expected_calls.push((Input::ResponderFlight,0,Address::Session(1,1))) }
    }
    let actual=log.borrow();
    assert_eq!(queue.calls.len(),expected_calls.len());assert_eq!(actual.len(),queue.calls.len());
    for (i,((call,address,word),(ch,ctx,addr))) in actual.iter().zip(expected_calls).enumerate(){
        assert_eq!(*call,queue.calls[i]);assert_eq!(call.channel,ch);assert_eq!(call.context,ctx);
        assert_eq!(*address,addr);assert_eq!(*word,10+i as u64);
    }
}
// The *same* verified policy stops after the first arm's public key and
// continues after the second arm's key, using no arm identifier as its input.
fn shared_policy<const SIDE:u8>(flip:bool){
    let policy=KeyPolicy{base:Request{challenge:vec![9;32],deployment:[[8;32];4],request:9,response:8},cap:2,stop:3};
    let log=Rc::new(RefCell::new(Vec::new()));
    let port=Port::<SIDE>{log:log.clone(),silent_second:false};
    let mut issuer=Authority{deny_second:false};
    let (r,t)=acquire::<u16,u8,Agent,_,_,_,Public>(3,1,&policy,2,&mut issuer,&mut Challenges::new(),port,(10..19).rev().collect());
    let closed=SIDE==3;
    assert_eq!(t.end,if closed{End::Policy}else{End::Limit});
    assert_eq!(t.attempts.len(),if closed{1}else{2});
    let (vote,queue)=finish::<u16,u8,Agent,_>(r,1,1,&[false],flip);
    assert_eq!(vote,flip);
    let actual=log.borrow();
    assert_eq!(queue.calls.len(),if closed{3}else{6});assert_eq!(queue.calls.len(),actual.len());
    assert_eq!(queue.calls.last().unwrap().channel,if closed{Input::Prologue}else{Input::ResponderFlight});
    for (i,(call,_,word)) in actual.iter().enumerate(){assert_eq!(*call,queue.calls[i]);assert_eq!(*word,10+i as u64);}
}
fn main(){
    for flip in [false,true]{for case in 0..6{check::<3>(case,flip);check::<7>(case,flip)} shared_policy::<3>(flip);shared_policy::<7>(flip);}
    println!("28 sequential application checks; the same verified public-key policy stops on one arm and resumes on the other; both challenger arms retained the first context after the second, one start and cumulative words; repeated and adaptive challenges, terminal refusal and silence, ready policy stop, zero horizon, empty policy stop, both vote orientations");
}
