use confined_boundary::{activation::{self,Buffer,Initiator,Responder},effects,noise_nk};
use confined_tee::noise::Primitives;
use sha2::{Digest,Sha256};
use snow::resolvers::DefaultResolver;
include!("receipt_hash.in");

struct Writer { limit:usize, bytes:Vec<u8> }
impl effects::Io for Writer {
    fn write_all(&mut self,b:&[u8])->bool {
        let n=b.len().min(self.limit-self.bytes.len());self.bytes.extend_from_slice(&b[..n]);n==b.len()
    }
    fn flush(&mut self)->bool {true}
    fn read_exact(&mut self,_:&mut[u8])->bool {panic!("receipt write only")}
}
fn worker(owner:usize)->(Buffer,Initiator<Primitives>,Responder<Primitives>) {
    let primitives=||Primitives::new(Box::new(DefaultResolver)).unwrap();
    let mut service=primitives();
    let (secret,public)=service.keypair().unwrap();
    let binding=Sha256::digest(owner.to_be_bytes()).into();
    let s=noise_nk::responder(service,secret,&binding);
    let mut first=[0;48];let mut second=[0;48];
    let i=noise_nk::initiate(primitives(),&public,&binding,&mut first).unwrap();
    let s=noise_nk::finish_responder(s,&first,&mut second).unwrap();
    let i=noise_nk::finish_initiator(i,&second).unwrap();
    let (q,i)=activation::request(owner,i,16392,61440).unwrap();
    (q,i,Responder::enroll(owner,s,16392,61440))
}
fn part(b:&mut Buffer,owner:usize,phase:u8,budget:usize,length:usize,end:bool)->Vec<u8>{
    let (slice,done)=b.read(owner,phase,budget).unwrap();
    assert_eq!((slice.len(),done),(length,end));slice.to_vec()
}
#[test]
fn addressed_exchange() {
    let (mut qa,mut ia,mut sa)=worker(0);
    let (mut qb,mut ib,mut sb)=worker(1);
    let mut full=Writer{limit:36,bytes:vec![]};
    let mut short=Writer{limit:35,bytes:vec![]};

    assert!(qa.read(1,3,9).is_none());assert!(qa.read(0,4,9).is_none());
    assert!(qa.read(0,3,0).is_none());assert!(activation::respond(&mut sa,&qa).is_none());
    let header=part(&mut qa,0,3,4,4,false);
    assert_eq!(header,16421u32.to_be_bytes());
    assert!(activation::respond(&mut sa,&qa).is_none());
    part(&mut qa,0,3,16421,16421,false);
    assert!(activation::respond(&mut sa,&qa).is_none());
    part(&mut qa,0,3,1,0,true);
    assert!(qa.read(0,3,1).is_none());
    assert!(activation::respond(&mut sb,&qa).is_none());
    assert!(activation::receipt::<_,_,ReceiptHash>(&mut ia,&qa,&mut full).is_none());
    let mut ra=activation::respond(&mut sa,&qa).unwrap();
    assert!(activation::respond(&mut sa,&qa).is_none());

    // A short final chunk includes the last ciphertext byte and ends the phase.
    let other=part(&mut qb,1,3,16426,16425,true);
    assert_eq!(&other[..4],&16421u32.to_be_bytes());
    let mut rb=activation::respond(&mut sb,&qb).unwrap();
    assert!(activation::receipt::<_,_,ReceiptHash>(&mut ia,&ra,&mut full).is_none());
    assert!(ra.read(0,3,1).is_none());
    let mut a=part(&mut ra,0,4,7,7,false);
    assert_eq!(&a[..4],&61470u32.to_be_bytes());
    assert!(activation::receipt::<_,_,ReceiptHash>(&mut ia,&ra,&mut full).is_none());
    a.extend(part(&mut ra,0,4,61467,61467,false));
    assert!(activation::receipt::<_,_,ReceiptHash>(&mut ia,&ra,&mut full).is_none());
    assert!(full.bytes.is_empty());part(&mut ra,0,4,99,0,true);
    assert!(activation::receipt::<_,_,ReceiptHash>(&mut ib,&ra,&mut short).is_none());
    assert!(short.bytes.is_empty());
    let b=part(&mut rb,1,4,61475,61474,true);
    assert_ne!(&a[4..],&b[4..]);
    assert!(activation::receipt::<_,_,ReceiptHash>(&mut ia,&rb,&mut full).is_none());
    assert!(full.bytes.is_empty());
    assert_eq!(activation::receipt::<_,_,ReceiptHash>(&mut ib,&rb,&mut short),Some(false));
    assert_eq!(activation::receipt::<_,_,ReceiptHash>(&mut ia,&ra,&mut full),Some(true));
    assert_eq!(full.bytes,[&32u32.to_be_bytes()[..],&Sha256::digest(&a[4..])].concat());
    assert_eq!(short.bytes,[&32u32.to_be_bytes()[..],&Sha256::digest(&b[4..])].concat()[..35]);
    assert!(activation::receipt::<_,_,ReceiptHash>(&mut ia,&ra,&mut full).is_none());
    short.limit=36;
    assert!(activation::receipt::<_,_,ReceiptHash>(&mut ib,&rb,&mut short).is_none());
    assert_eq!((full.bytes.len(),short.bytes.len()),(36,35));
    println!("workers=2 request=16425 response=61474 complete_receipt=36 short_receipt=35 retries=refused");
}
