// Software-only interpretation of the game, using the public Coins of this
// fixture. The independent peer keeps its ordinary, opaque Noise channel.
use super::*;
use application_frame::Transfer;
use confined_boundary::{effects,noise_nk::{Primitives as _,Secret as _}};
use issued_inputs::{Adapter,Cursor,Submission};
use issued_outputs::{Issued,Packet,Private,ProtectedSink,RawPort,Replies,Reply,Setup,Status};

fn frame(body:&[u8])->Vec<u8> {
    [(body.len() as u32).to_be_bytes().as_slice(),body].concat()
}
fn packet(f:Flight)->Packet {
    Packet{point:f[..32].try_into().unwrap(),tag:f[32..].to_vec(),frame:frame(&f)}
}
fn primitives()->noise::Primitives {
    noise::Primitives::new(Box::new(Coins(39))).unwrap()
}
fn setup()->Setup {Setup{hash_key:vec![31;32],profile:b"selected test deployment".to_vec(),anchor:vec![97;65]}}

pub(super) struct Sink(pub(super) Rc<RefCell<Audit>>);
impl ProtectedSink for Sink {
    fn retain(&mut self,value:Private) {self.0.borrow_mut().protected.push(value);}
}

// All scalars here are fixed, public test inputs. Recompute the model's
// release fields independently of either endpoint's opaque native channel.
fn release(seed:u8,first:&Flight,second:&Flight)->Status {
    let mut p=primitives();
    let key=first[..32].try_into().unwrap();
    let sk=p.import(&[seed;32]);
    let ek=p.import(&[seed+1;32]);
    assert_eq!(p.public(&ek),second[..32]);
    let dh1=p.dh(&sk,&key).unwrap();
    let dh2=p.dh(&ek,&key).unwrap();
    let initial=p.import(&noise_nk::protocol_name());
    let (ck1,_)=noise_nk::hkdf(&mut p,&initial,dh1.bytes());
    let (ck2,_)=noise_nk::hkdf(&mut p,&ck1,dh2.bytes());
    let (rx,tx)=noise_nk::hkdf(&mut p,&ck2,&[]);
    Status::Leak(*rx.bytes(),*tx.bytes())
}

impl RawPort for Game {
    fn exchange(&mut self,input:&Submission<'_>)->Option<Reply> {
        let (at,arg)=inputs::arguments(input);
        let cursor=Cursor::NextResponder(at.context as u128+1);
        let result=self.call(at,&arg);
        Some(match (result,arg) {
            (Answer::Started,Payload::Start)=>Reply::Start(setup(),Cursor::Genesis),
            (Answer::Refused,Payload::Issue(..))=>Reply::Context(cursor,Issued::Refused),
            (Answer::Ready(body),Payload::Issue(_,ch))=>Reply::Context(cursor,Issued::Ready(frame(&ch),frame(&body))),
            (Answer::First(f),Payload::First)=>Reply::First(packet(f)),
            (Answer::Protected(f),Payload::Peer(_))=>Reply::Second(packet(f),Status::Ok),
            (Answer::External(f),Payload::Peer(first))=>Reply::Second(packet(f),release(16+9*at.context as u8,&first,&f)),
            (Answer::Finished,Payload::Finish(_))=>Reply::Finish(Status::Ok),
            (Answer::Cipher(ct),Payload::Request(..))=>Reply::Request(0,ct.clone(),frame(&ct)),
            (Answer::Cipher(ct),Payload::Response(..))=>Reply::Response(0,ct.clone(),frame(&ct)),
            (Answer::Receipt(d),Payload::Deliver(_))=>Reply::Receipt(frame(&d)),
            (Answer::Quiet,_)=>return None,
            _=>panic!("unexpected native result"),
        })
    }
}

pub(super) fn external_wire(audit:&Rc<RefCell<Audit>>,first:Flight,second:Flight,mut peer:Channel) {
    let Some(Private::External(mut pending))=audit.borrow_mut().protected.pop() else {panic!()};
    let mut bytes=Vec::new();
    assert_eq!(pending.pending(),&[0,0,0,48]);
    assert!(pending.advance(Transfer::Interrupted).is_empty());
    for n in [1,3,19,29] {bytes.extend_from_slice(pending.advance(Transfer::Progress(n)));}
    assert_eq!(bytes,frame(&second));
    let material=pending.flush(true).unwrap().bind(0).unwrap();
    assert_eq!((material.first,material.second),(first,second));
    let body=b"\x01clientIDtest";
    let mut req=vec![0;body.len()+16];peer.seal_once(body,&mut req).unwrap();
    let mut p=primitives();let rx=p.import(&material.receive);
    let mut plain=vec![0;body.len()];assert_eq!(p.open(&rx,0,&[],&req,&mut plain),Some(body.len()));
    assert_eq!(plain,body);
    let response=b"\x02clientID\x00reply";let tx=p.import(&material.send);
    let mut ct=vec![0;response.len()+16];p.seal(&tx,0,&[],response,&mut ct);
    assert_eq!(open(&mut peer,&ct).unwrap(),response);
    let Some(Private::Boot(s))=audit.borrow_mut().protected.pop() else {panic!()};
    assert_eq!((s.hash_key,s.profile,s.anchor),(vec![31;32],setup().profile,vec![97;65]));
    assert!(audit.borrow().protected.is_empty());
}

struct Script {replies:std::collections::VecDeque<Option<Reply>>,calls:Rc<RefCell<usize>>}
impl RawPort for Script {
    fn exchange(&mut self,_:&Submission<'_>)->Option<Reply> {
        *self.calls.borrow_mut()+=1;self.replies.pop_front().unwrap()
    }
}
fn fixture_raw(seq:Vec<Option<Reply>>)->(Relay<Adapter<Replies<Script,Sink>>>,Rc<RefCell<usize>>,Rc<RefCell<Audit>>) {
    let calls=Rc::new(RefCell::new(0));let audit=Rc::new(RefCell::new(Audit::default()));
    let script=Script{replies:seq.into(),calls:calls.clone()};
    (Relay::new(Adapter::new(Replies::new(script,Sink(audit.clone()))),5,5),calls,audit)
}
fn started()->Option<Reply>{Some(Reply::Start(setup(),Cursor::Genesis))}
fn ready()->Option<Reply> {
    let evidence=[8;1];
    let mut bytes=vec![0;offer::HEADER+evidence.len()];
    assert!(offer::encode(&mut bytes,offer::Offer{key:[9;32],deployment:[[4;32];4],max_request:24,max_response:32,evidence:&evidence}));
    Some(Reply::Context(Cursor::NextResponder(1),Issued::Ready(frame(&[1;32]),frame(&bytes))))
}
struct Host {allow:Vec<usize>,asked:Vec<Vec<u8>>,written:Vec<u8>,flush:bool}
impl effects::Io for Host {
    fn read_exact(&mut self,_:&mut[u8])->bool {panic!("unexpected read")}
    fn write_all(&mut self,b:&[u8])->bool {
        self.asked.push(b.to_vec());
        let n=self.allow.remove(0).min(b.len());
        self.written.extend_from_slice(&b[..n]); n==b.len()
    }
    fn flush(&mut self)->bool {self.flush}
}
fn write_case(header:usize,body:usize,flush:bool) {
    let ct=vec![33u8;26];
    let mut io=Host{allow:vec![header,body],asked:Vec::new(),written:Vec::new(),flush};
    let ok=issued_outputs::issued_public::write(Answer::Cipher(Rc::new(ct.clone())),&mut io,61466).unwrap().is_ok();
    let want=frame(&ct);
    let count=if header<4 {header}else{4+body.min(26)};
    assert_eq!(io.written,want[..count]);assert_eq!(ok,header==4 && body>=26 && flush);
    assert_eq!(io.asked.first().unwrap(),&want[..4]);
    assert_eq!(io.asked.get(1),if header==4 {Some(&ct)} else {None});
}
pub(super) fn checks() {
    for h in 0..=4 {for b in 0..=26 {for f in [false,true] {write_case(h,b,f);}}}
    for raw in [Some(Reply::Context(Cursor::NextResponder(2),Issued::Refused)),
                Some(Reply::Context(Cursor::NextResponder(1),Issued::Ready(frame(&[2;32]),frame(&[1])))),
                Some(Reply::Context(Cursor::NextResponder(1),Issued::Ready(frame(&[1;32]),vec![0,0,0,2,1]))),
                Some(Reply::Context(Cursor::NextResponder(1),Issued::Ready(frame(&[1;32]),frame(&[0;177])))),
                Some(Reply::Receipt(frame(&[0;32])))] {
        let (mut relay,calls,_)=fixture_raw(vec![started(),raw]);
        assert!(matches!(relay.issue([1;32]).unwrap().1,Answer::Fault));
        assert!(relay.issue([1;32]).is_none() && relay.enroll(0).is_none());
        assert!(relay.traffic(0,Payload::First,None).is_none());assert_eq!(*calls.borrow(),2);
    }
    let (mut relay,calls,audit)=fixture_raw(vec![started(),ready(),Some(Reply::Second(packet([8;48]),Status::Ok)),Some(Reply::Finish(Status::Ok))]);
    relay.issue([1;32]).unwrap();
    relay.traffic(0,Payload::Peer([9;48]),None).unwrap();
    assert!(matches!(relay.traffic(0,Payload::Receive(vec![6;26]),None),Some((Answer::Fault,Owner::Missing))));
    assert!(relay.issue([2;32]).is_none());assert_eq!(*calls.borrow(),4);assert_eq!(audit.borrow().protected.len(),1);
    for cut in 0..=52 {
        for flush in [false,true] {
            let (mut relay,_,audit)=fixture_raw(vec![started(),ready(),Some(Reply::Second(packet([8;48]),Status::Leak([1;32],[2;32])))]);
            relay.issue([1;32]).unwrap();relay.traffic(0,Payload::Peer([9;48]),None).unwrap();
            let Some(Private::External(mut w))=audit.borrow_mut().protected.pop() else {panic!()};
            let mut written=Vec::new();if cut>0 {written.extend_from_slice(w.advance(Transfer::Progress(cut.min(4))));}
            if cut>4 {written.extend_from_slice(w.advance(Transfer::Progress(cut-4)));}
            assert_eq!(written,frame(&[8;48])[..cut]);
            let next=w.flush(flush);assert_eq!(next.is_some(),flush && cut==52);
            if let Some(handle)=next {assert!(handle.bind(1).is_none());}
        }
    }
    println!("270 host write cuts, 106 external flush cuts, 6 terminal fault schedules");
}
