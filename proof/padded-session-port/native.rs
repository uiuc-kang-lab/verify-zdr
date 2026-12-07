use confined_boundary::{attestation_acceptance as acceptance,attestation_path,effects,flights::{self,session::lane::Lane},
    generator,nitro_client::{Attested,Authority},noise_nk,policy,port::{Read,Part,Reply},preimage,read::Stop};
use confined_tee::{channel::{Error,EvidenceProvider,noise_initiator,server_primitives},noise::Primitives};
use sha2::{Digest,Sha256,Sha384};
use snow::resolvers::DefaultResolver;
use std::{env,fs,process::Command,sync::OnceLock};
include!("local_authority.in");
include!("receipt_hash.in");

impl Authority for TestAuthority {
    fn root(&self)->&[u8] {
        static ROOT:OnceLock<Vec<u8>>=OnceLock::new();
        ROOT.get_or_init(||fs::read(env::var("FIXTURE_ROOT").unwrap()).unwrap())
    }
    fn now(&self)->Option<u64>{Some(1_790_000_000)}
}
struct Cut(usize);
impl Stop for Cut {fn stop(&self,seen:&[u8])->bool{seen.len()>=self.0}}
fn lane(owner:usize,first:usize,second:usize,wrong:bool)->Option<Lane<Primitives>> {
    let mut issuer=TestAuthority{checks:0,issued:None};
    let mut source=server_primitives(&mut issuer,Box::new(DefaultResolver)).unwrap();
    let mut peer=Attested{authority:TestAuthority{checks:0,issued:None},noise:noise_initiator(Box::new(DefaultResolver))};
    let deployment=[[1;32],[2;32],[3;32],Sha256::digest(preimage::configuration(16392,61440)).into()];
    let pcrs=[[if wrong{9}else{1};48],[2;48],[3;48]];
    let measurement=Sha256::digest(acceptance::measurement_preimage(&pcrs));
    let policy=policy::Policy{platform:b"aws-nitro-enclaves-v1",measurement:&measurement,deployment:&deployment};
    let mut challenge=[0;32];
    std::io::Read::read_exact(&mut fs::File::open("/dev/urandom").unwrap(),&mut challenge).unwrap();
    let one=flights::begin::<Primitives,_,_,_,_>(&mut source,&mut peer,policy,&challenge,16392,61440,owner,&Cut(first))?;
    let two=flights::respond(one,&Cut(second))?;
    Lane::start(two)
}
struct Writer(Vec<u8>);
impl effects::Io for Writer {
    fn write_all(&mut self,b:&[u8])->bool{self.0.extend_from_slice(b);true}
    fn read_exact(&mut self,_:&mut[u8])->bool{panic!("receipt write only")}
    fn flush(&mut self)->bool{true}
}
fn read(l:&mut Lane<Primitives>,socket:usize,phase:u8,offset:usize,budget:usize)->Part{
    let key=Read{socket,phase,offset,budget};
    match l.read(key){Reply::Fragment(got,part)=>{assert!(got==key);part},_=>panic!("missing read tag")}
}
fn pending(l:&mut Lane<Primitives>,s:usize,p:u8,off:usize,n:usize){assert!(matches!(read(l,s,p,off,n),Part::Pending));}
fn data(l:&mut Lane<Primitives>,s:usize,p:u8,off:usize,budget:usize,n:usize,short:bool)->Vec<u8>{
    let Part::Bytes(b,end)=read(l,s,p,off,budget) else{panic!("expected returned bytes")};
    assert_eq!((b.len(),end),(n,short));b
}

#[test]
fn ports() {
    assert!(lane(0,52,52,true).is_none());
    assert!(lane(0,51,52,false).is_none());
    assert!(lane(0,52,51,false).is_none());
    let mut a=lane(0,52,52,false).unwrap();let mut b=lane(1,52,52,false).unwrap();
    let mut wa=Writer(Vec::new());let mut wb=Writer(Vec::new());
    pending(&mut a,1,3,0,4);pending(&mut a,0,2,0,4);pending(&mut a,0,3,1,4);pending(&mut a,0,3,0,0);
    pending(&mut a,0,4,0,1);
    let mut q=data(&mut a,0,3,0,11,11,false);assert_eq!(&q[..4],&16421u32.to_be_bytes());
    pending(&mut a,0,3,0,11);pending(&mut a,0,4,0,1);
    q.extend(data(&mut a,0,3,11,16414,16414,false));
    pending(&mut a,0,4,0,3);
    assert!(a.receipt::<_,ReceiptHash>(0,&mut wa).is_none());
    data(&mut a,0,3,16425,7,0,true);
    pending(&mut a,0,4,1,4);pending(&mut a,1,4,0,4);
    let qb=data(&mut b,1,3,0,16426,16425,true);assert_ne!(q,qb);
    // Lane::read has no ciphertext injection argument. Check its lower receiver's
    // rejection independently, using a fresh, genuinely established third session.
    let p=||Primitives::new(Box::new(DefaultResolver)).unwrap();
    let mut srv=p();let (k,pk)=srv.keypair().unwrap();let binding=[27;32];
    let s=noise_nk::responder(srv,k,&binding);let mut first=[0;48];
    let c=noise_nk::initiate(p(),&pk,&binding,&mut first).unwrap();let mut second=[0;48];
    let sc=noise_nk::finish_responder(s,&first,&mut second).unwrap();
    assert!(noise_nk::finish_initiator(c,&second).is_some());
    assert!(generator::respond(sc,16392,61440,&q).is_none());

    let mut r=data(&mut a,0,4,0,19,19,false);
    pending(&mut a,0,3,16425,1);pending(&mut a,0,4,0,19);pending(&mut b,0,4,0,1);
    let rb=data(&mut b,1,4,0,61475,61474,true);
    assert!(b.receipt::<_,ReceiptHash>(0,&mut wb).is_none());assert!(wb.0.is_empty());
    assert_eq!(b.receipt::<_,ReceiptHash>(1,&mut wb),Some(true));
    assert!(b.receipt::<_,ReceiptHash>(1,&mut wb).is_none());
    assert!(a.receipt::<_,ReceiptHash>(0,&mut wa).is_none());
    r.extend(data(&mut a,0,4,19,61455,61455,false));
    assert!(a.receipt::<_,ReceiptHash>(0,&mut wa).is_none());assert!(wa.0.is_empty());
    data(&mut a,0,4,61474,1,0,true);
    assert!(a.receipt::<_,ReceiptHash>(1,&mut wa).is_none());
    assert_eq!(a.receipt::<_,ReceiptHash>(0,&mut wa),Some(true));
    assert!(a.receipt::<_,ReceiptHash>(0,&mut wa).is_none());pending(&mut a,0,4,61474,1);
    assert_ne!(r,rb);
    for (frame,w) in [(r,wa),(rb,wb)]{
        assert_eq!(&frame[..4],&61470u32.to_be_bytes());
        assert_eq!(w.0,[&32u32.to_be_bytes()[..],&Sha256::digest(&frame[4..])].concat());
    }
    println!("approved=2 refused_policy=1 short_flights=2 crossed_ciphertext=refused receipts=36,36");
}
