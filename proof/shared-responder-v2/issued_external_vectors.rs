// Included in the synthetic enrolled-owner fixture to exercise its
// original measured connection, roster, private request and private response.
use issued_inputs::{Adapter, Cursor, Fields, Submission};
use issued_outputs::{Issued, Packet, Private, ProtectedSink, RawPort, Replies, Reply, Setup, Status};
use std::{cell::RefCell, rc::Rc};
use wire_origin::{Answer, Payload, Relay};

struct Issuer {
    first: [u8;48],
    second: [u8;48],
    release: bool,
    offer: Vec<u8>,
    case: Registered,
}
impl RawPort for Issuer {
    fn exchange(&mut self, input: &Submission<'_>) -> Option<Reply> {
        use query_driver::{Address, Input as Port};
        Some(match (input.port,input.address,input.fields) {
            (Port::Start,Address::Root,Fields::Unit) =>
                Reply::Start(Setup{hash_key:vec![0x91;32],profile:vec![0x44;32],anchor:vec![0x65;65]},Cursor::Genesis),
            (Port::Context,Address::Context(1),Fields::Issue(Cursor::Genesis,ch)) => {
                if self.case==Registered::Refused {return Some(Reply::Context(Cursor::NextResponder(1),Issued::Refused));}
                if self.case==Registered::Silent {return None;}
                Reply::Context(Cursor::NextResponder(1),Issued::Ready(frame(ch),self.offer.clone()))
            }
            (Port::Context,Address::Context(2),Fields::Issue(Cursor::NextResponder(1),ch)) =>
                Reply::Context(Cursor::NextResponder(2),Issued::Ready(frame(ch),self.offer.clone())),
            (Port::ResponderFlight,Address::Session(1,1),Fields::Peer(key,tag)) => {
                assert_eq!([key,tag].concat(),self.first);
                let f=packet(self.second);
                let status=if self.release {Status::Leak([0x51;32],[0x62;32])} else {Status::Ok};
                Reply::Second(Packet{point:f.key,tag:f.tag.to_vec(),frame:frame(&self.second)},status)
            }
            _ => panic!("unexpected query on external path"),
        })
    }
}
struct Capture(Rc<RefCell<Vec<Private>>>);
impl ProtectedSink for Capture {
    fn retain(&mut self,entry:Private) {self.0.borrow_mut().push(entry);}
}

#[derive(Copy, Clone, PartialEq)]
enum Registered {
    Good, Protected, Early, Failed, Epoch, Owner, Attempt, Binding, First, Second,
    Wire, InvalidTag, IncompleteRequest, ResponseFlush, Receipt, Key, Challenge, Config, Limits, Refused, Silent,
}
// The binding must change when any public input changes. This digest is a
// deterministic fixture primitive and carries no collision-resistance claim.
struct BindingProvider;
impl server::Primitives for BindingProvider {
    type Private=Secret;
    type Handshake=nk::Handshake<Toy>;
    fn generate(&mut self)->Option<(Secret,[u8;32])> {Provider.generate()}
    fn sha256(bytes:&[u8])->[u8;32] {Hash::digest(bytes)}
    fn build_responder(&mut self,private:Secret,key:&[u8;32],binding:&[u8;32])->Option<Self::Handshake> {
        Provider.build_responder(private,key,binding)
    }
    fn evidence(&mut self,binding:&[u8;32])->Option<Vec<u8>> {Provider.evidence(binding)}
}
struct Offered { network: Network, offer: Vec<u8> }
impl Io for Offered {
    fn read_exact(&mut self,b:&mut [u8])->bool {self.network.read_exact(b)}
    fn write_all(&mut self,b:&[u8])->bool {self.network.write_all(b)}
    fn flush(&mut self)->bool {
        if self.network.peer.is_some() {self.offer=self.network.written.clone();}
        self.network.flush()
    }
}

fn registered(case:Registered) {
    use application_frame::Transfer as OutputTransfer;
    use external_continuation::{issue_epoch,IssuedPeer};
    use Registered::*;
    let mut roster=owned::Roster::new(vec![false,true]);
    let mut deployment=[[0x44;32];4];
    deployment[3]=Hash::digest(&confined_boundary::preimage::configuration(64,64));
    let epoch=measured::provision(BindingProvider,deployment,64,64);
    let (service,peer)=owned::enroll(&mut roster,1,epoch,Toy::local(0x19),Function).unwrap();
    let network=Network {
        input:frame(&[0x48;32]).into(),written:vec![],peer:Some(peer),pending:None,ticket:None,
        first:[0;48],second:[0;48],session:Session{key:[0;32],binding:[0;32]},
    };
    let mut io=Offered{network,offer:vec![]};
    let mut owner=owned::connect(service,&mut io).result.unwrap();
    let network=io.network;
    let ticket=network.ticket.unwrap();
    let mut request=ticket.ciphertext().to_vec();
    let grant=owned::external_grant(&mut owner,ticket,&request).unwrap();
    let (mut first,mut second)=(network.first,network.second);
    if case==First {first[47]^=1;}
    if case==Second {second[0]^=1;}
    if case==Key {io.offer[4+4]^=1;}
    if case==Binding {io.offer[4+36]^=1;}
    if case==Config {io.offer[4+132]^=1;}
    if case==Limits {io.offer[4+164..4+168].fill(0);}
    let log=Rc::new(RefCell::new(Vec::new()));
    let port=Replies::new(Issuer{first,second,release:case!=Protected,offer:io.offer,case},Capture(log.clone()));
    let mut relay=Relay::new(Adapter::new(port),2,0);
    let mut ch=[0x48;32];
    if case==Challenge {ch[31]^=1;}
    let (answer,epoch)=issue_epoch::<BindingProvider,_,_>(&mut relay,ch);
    if matches!(case,Config|Limits|Refused|Silent) {
        assert!(epoch.is_none());
        match case {
            Refused=>assert!(matches!(answer,Some((0,Answer::Refused)))),
            Silent=>assert!(matches!(answer,Some((0,Answer::Quiet)))),
            _=>assert!(matches!(answer,Some((0,Answer::Ready(_))))),
        }
        return;
    }
    assert!(matches!(answer,Some((0,Answer::Ready(_)))));
    let epoch=if case==Epoch {issue_epoch::<BindingProvider,_,_>(&mut relay,[0x77;32]).1} else {epoch};
    let (reply,_)=relay.traffic(0,Payload::Peer(first),None).unwrap();
    let mut entries=log.borrow_mut();
    assert!(matches!(entries.remove(0),Private::Boot(_)));
    if case==Protected {
        assert!(matches!(reply,Answer::Protected(f) if f==second));assert!(entries.is_empty());return;
    }
    assert!(matches!(reply,Answer::External(f) if f==second));
    let Private::External(mut pending)=entries.pop().unwrap() else {panic!()};
    assert!(entries.is_empty());
    let mut sent=Vec::new();
    for n in [2,2,13,35] {
        if case==Early && n==35 {break;}
        sent.extend_from_slice(pending.advance(OutputTransfer::Progress(n)));
    }
    assert_eq!(frame(&second)[..sent.len()],sent);
    let flushed=pending.flush(case!=Failed);
    if matches!(case,Early|Failed) {assert!(flushed.is_none());return;}
    let label=owned::Label{client:usize::from(case!=Owner),attempt:u64::from(case==Attempt)};
    let ready=IssuedPeer::connect(flushed.unwrap(),epoch.unwrap(),label);
    if case==Epoch {assert!(ready.is_none());return;}
    let mut ready=ready.unwrap();
    if case==Wire {request[12]^=1;}
    if case==InvalidTag {*request.last_mut().unwrap()^=1;}
    let bytes=frame(&request);
    let mut pos=0;
    while let ReadStatus::Need(need)=ready.read_status() {
        if case==IncompleteRequest && pos==4 {break;}
        let count=need.min(4);
        assert!(ready.read(Transfer::Progress(&bytes[pos..pos+count])));
        pos+=count;
    }
    let writer=ready.answer(Toy{seed:0,check_keys:true},grant);
    if !matches!(case,Good|ResponseFlush|Receipt) {assert!(writer.is_none());return;}
    let mut writer=writer.unwrap();
    let mut sent=Vec::new();
    while writer.status()==WriteStatus::Pending {
        let n=writer.pending().len().min(3);
        sent.extend_from_slice(writer.advance(Transfer::Progress(n)));
    }
    let record=[b"\x02owner-id\0mine".as_slice(),&[0xac;16]].concat();
    assert_eq!(sent,frame(&record));
    let receipt=writer.finish(case!=ResponseFlush);
    if case==ResponseFlush {assert!(receipt.is_none());return;}
    let mut receipt=receipt.unwrap();
    let mut digest=Hash::digest(&record);
    if case==Receipt {digest[0]^=1;}
    for chunk in [&32u32.to_be_bytes()[..],&digest[..]] {
        assert!(receipt.read(Transfer::Progress(chunk)));
    }
    assert_eq!(receipt.accept::<Hash>(),case==Good);
}

pub(super) fn verify_registered() {
    use Registered::*;
    for case in [Good,Protected,Early,Failed,Epoch,Owner,Attempt,Binding,First,Second,Wire,
                 InvalidTag,IncompleteRequest,ResponseFlush,Receipt,Key,Challenge,Config,Limits,Refused,Silent] {registered(case);}
    println!("21 issued responder, registered grant, ciphertext and receipt cases");
}
