// Local functional check. The evidence consists of the public binding bytes.
use confined_boundary::{client, exchange, handshake, issued::Issued, noise_nk as nk, offer, policy, preimage, server};
use nk::{Primitives as _,Secret as _};
use snow::resolvers::DefaultResolver;
mod memory;
mod noise;

fn engine()->noise::Primitives {
    noise::Primitives::new(Box::new(DefaultResolver)).unwrap()
}
fn hash(bytes:&[u8])->[u8;32] {
    *engine().hash(&[],bytes).bytes()
}

struct Issuer { generated:usize }
impl server::Primitives for Issuer {
    type Private=noise::Secret;
    type Handshake=nk::Handshake<noise::Primitives>;
    fn generate(&mut self)->Option<(Self::Private,[u8;32])> {
        self.generated+=1;
        engine().keypair()
    }
    fn sha256(bytes:&[u8])->[u8;32] { hash(bytes) }
    fn build_responder(&mut self,key:Self::Private,_:&[u8;32],binding:&[u8;32])->Option<Self::Handshake> {
        Some(nk::Handshake::responder(engine(),key,binding))
    }
    fn evidence(&mut self,binding:&[u8;32])->Option<Vec<u8>> { Some(binding.to_vec()) }
}

struct Fixture { accept:bool }
impl client::Primitives for Fixture {
    type Handshake=nk::Handshake<noise::Primitives>;
    fn sha256(bytes:&[u8])->[u8;32] { hash(bytes) }
    fn verify_evidence(&mut self,evidence:&[u8])->Option<client::Claims> {
        self.accept.then_some(client::Claims { platform:b"local".to_vec(),measurement:b"fixture".to_vec(),
            debug:false,application_enclave:true,tcb:policy::Tcb::UpToDate,binding:evidence.try_into().ok()? })
    }
    fn build_initiator(&mut self,key:&[u8;32],binding:&[u8;32])->Option<Self::Handshake> {
        Some(nk::Handshake::initiator(engine(),key,binding))
    }
}

fn main() {
    let nonce=[9u8;32];
    let mut deployment=[[7u8;32];4];
    deployment[3]=hash(&preimage::configuration(64,64));
    let policy=|| policy::Policy { platform:b"local",measurement:b"fixture",deployment:&deployment };
    let mut issuer=Issuer {generated:0};
    for accept in [false,true] {
        let out=exchange::connect(&mut Fixture{accept},&mut issuer,policy(),&nonce,&deployment,64,64);
        assert_eq!(out.is_some(),accept);
    }
    let issue=Issued::issue(&mut issuer,&nonce,&deployment,64,64).unwrap();
    let offered=offer::decode(issue.bytes()).unwrap();
    let binding=hash(&preimage::binding(&nonce,&offered.key,&hash(&preimage::deployment(&deployment))));
    assert_eq!(offered.evidence,binding);
    let client=nk::Handshake::initiator(engine(),&offered.key,&binding);
    let mut first=[0u8;48];
    let client=handshake::initiate(client,&mut first).unwrap();
    let mut second=[0u8;48];
    let service=issue.respond(&first,&mut second).unwrap();
    let mut pair=confined_boundary::issued::traffic(client,service,&second).unwrap();
    for record in [b"request".as_slice(),b"response".as_slice()] {
        let cipher=pair.send(record).unwrap();
        assert_eq!(cipher.len(),record.len()+16);
        assert_eq!(pair.open(&cipher).unwrap(),record);
    }
    assert!(pair.send(b"repeat").is_none());
    assert_eq!(issuer.generated,3);
    println!("offer rejected; offer approved; original channels opened request and response; repeated send declined");
}
