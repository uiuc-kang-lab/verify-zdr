//! Replay driver::answer from each worker's previously exposed bytes.
#[cfg(not(test))]
mod driver;
#[cfg(not(test))]
use driver::{answer,Local,Socket};
#[cfg(not(test))]
use std::{env,fs,io::{self,BufRead,Write},path::Path};

#[cfg(not(test))]
#[derive(Default)]
struct History { phase:usize, offset:usize, request:Vec<u8>, response:Vec<u8> }
#[cfg(not(test))]
impl History {
    fn public(&self)->Socket<'_> {
        Socket{phase:self.phase,offset:self.offset,
            request:(!self.request.is_empty()).then_some(&self.request),
            response:(!self.response.is_empty()).then_some(&self.response)}
    }
    fn ingest(&mut self,data:&[u8],short:bool) {
        match self.phase {3=>self.request.extend_from_slice(data),4=>self.response.extend_from_slice(data),_=>{}}
        if short {self.phase+=1;self.offset=0;} else {self.offset+=data.len();}
    }
}

#[cfg(not(test))]
fn probe() {
    assert!(matches!(answer(&[],8,0),Local::ZeroBudget));
    assert!(matches!(answer(&[],8,1),Local::MissingWorker));
    let incomplete=[0,0,0,2,91];
    let complete=[0,0,0,2,91,92];
    let inconsistent=[0,0,0,1,91,92];
    let unknown_width=[255,255,255,255];
    for phase in [3,4] {
        let socket=|prefix,offset|Socket{phase,offset,request:(phase==3).then_some(prefix),response:(phase==4).then_some(prefix)};
        for (prefix,offset) in [(&complete[..0],0),(&complete[..1],1),(&complete[..2],2),
            (&complete[..3],3),(&complete[..4],4),(&incomplete[..],5),(&complete[..],5),
            (&inconsistent[..],6),(&unknown_width[..],4)] {
            assert!(matches!(answer(&[socket(prefix,offset)],0,1),Local::Delegate));
        }
        // A forged, self-consistent shorter prefix cannot be identified from
        // the observed state alone. The formal exactness lemma needs faithful bytes.
        let forged=[0,0,0,1,91];
        assert!(matches!(answer(&[socket(&forged,5)],0,1),Local::End));
        assert!(matches!(answer(&[socket(&complete,6)],0,1),Local::End));
        assert!(matches!(answer(&[socket(&[0;4],4)],0,1),Local::End));
        assert!(matches!(answer(&[socket(&complete,6)],0,0),Local::ZeroBudget));
    }
    assert!(matches!(answer(&[Socket{phase:5,offset:0,request:None,response:None}],0,1),Local::Finished));
}

#[cfg(not(test))]
fn main() {
    probe();
    let dir=env::args_os().nth(1).expect("public provider frame directory");
    let mut history:Vec<History>=Vec::new();
    let mut stdout=io::stdout().lock();
    for line in io::stdin().lock().lines(){
        let line=line.unwrap();
        let mut fields=line.split_ascii_whitespace();
        let op=fields.next().unwrap();
        let worker:usize=fields.next().unwrap().parse().unwrap();
        match op {
            "launch"=>{assert_eq!(worker,history.len());history.push(History::default());}
            "read"=>{
                let budget=fields.next().unwrap().parse().unwrap();
                let visible:Vec<_>=history.iter().map(History::public).collect();
                let cursor=&history[worker];
                let (returned,local)=match answer(&visible,worker,budget) {
                    Local::End=>(Vec::new(),true),
                    Local::Delegate=>{
                        // Only this fixture fallback can inspect the captured phase frame.
                        let file=Path::new(&dir).join(format!("{}-{}",worker,cursor.phase));
                        let frame=fs::read(file).unwrap();
                        let remain=&frame[cursor.offset..];
                        (remain[..budget.min(remain.len())].to_vec(),false)
                    }
                    _=>panic!("unexpected administrative answer on reached captured read"),
                };
                let short=returned.len()<budget;
                stdout.write_all(&[u8::from(local),u8::from(short)]).unwrap();
                stdout.write_all(&(returned.len() as u32).to_be_bytes()).unwrap();
                stdout.write_all(&returned).unwrap();
                history[worker].ingest(&returned,short);
            }
            "receive"|"confirm"=>{assert_eq!(history[worker].phase,5);}
            _=>panic!("unknown activation"),
        }
        assert!(fields.next().is_none());
    }
    assert_eq!(history.len(),2);
    let public:Vec<_>=history.iter().map(History::public).collect();
    for worker in 0..2 {assert!(matches!(answer(&public,worker,1),Local::Finished));}
}

#[cfg(test)]
mod transport {
    use confined_boundary::{effects,generator,noise_nk};
    use confined_tee::noise::Primitives;
    use sha2::{Digest,Sha256};
    use snow::resolvers::DefaultResolver;

    struct Writer { bytes:Vec<u8>,limit:usize }
    impl effects::Io for Writer {
        fn write_all(&mut self,b:&[u8])->bool {
            let n=(self.limit-self.bytes.len()).min(b.len());
            self.bytes.extend_from_slice(&b[..n]);n==b.len()
        }
        fn read_exact(&mut self,_:&mut[u8])->bool {panic!("unexpected read")}
        fn flush(&mut self)->bool {true}
    }
    include!("receipt_hash.in");

    fn session()->(noise_nk::Channel<Primitives>,noise_nk::Channel<Primitives>) {
        let primitives=||Primitives::new(Box::new(DefaultResolver)).unwrap();
        let mut service=primitives();
        let (static_key,public)=service.keypair().unwrap();
        let binding=Sha256::digest(b"local simulator application traffic fixture").into();
        let server=noise_nk::responder(service,static_key,&binding);
        let mut first=[0;48];
        let client=noise_nk::initiate(primitives(),&public,&binding,&mut first).unwrap();
        let mut second=[0;48];
        let server=noise_nk::finish_responder(server,&first,&mut second).unwrap();
        (noise_nk::finish_initiator(client,&second).unwrap(),server)
    }
    #[test]
    fn generated_exchange() {
        for mode in ["complete","short_receipt","tampered_request","tampered_response","wrong_session"] {
            let (client,server)=session();
            let (mut q,pending)=generator::request(client,16392,61440).unwrap();
            assert_eq!((q.len(),&q[..4]),(16425,&16421u32.to_be_bytes()[..]));
            if mode=="tampered_request" {q[19]^=1;}
            let server=if mode=="wrong_session" {session().1}else{server};
            let response=generator::respond(server,16392,61440,&q);
            if mode=="tampered_request" || mode=="wrong_session" {assert!(response.is_none());continue;}
            let mut r=response.unwrap();
            assert_eq!((r.len(),&r[..4]),(61474,&61470u32.to_be_bytes()[..]));
            if mode=="tampered_response" {r[39]^=1;}
            let mut writer=Writer{bytes:Vec::new(),limit:if mode=="short_receipt"{35}else{36}};
            let ok=pending.finish::<_,ReceiptHash>(&mut writer,&r);
            assert_eq!(ok,mode=="complete");
            let expected=[&32u32.to_be_bytes()[..],&Sha256::digest(&r[4..])[..]].concat();
            let n=match mode {"complete"=>36,"short_receipt"=>35,_=>0};
            assert_eq!(writer.bytes,expected[..n]);
        }
        // Authenticated, canonical-width encryption of a different token budget.
        // The responder must reject even when its AEAD open succeeds.
        let (mut client,server)=session();
        let mut m=confined_boundary::stock::dummy(confined_boundary::Direction::Initiator,16392);
        assert_eq!(m[20],1);m[20]=2;
        let mut q=vec![0;16425];q[..4].copy_from_slice(&16421u32.to_be_bytes());
        assert_eq!(client.seal_once(&m,&mut q[4..]).unwrap(),16421);
        assert!(generator::respond(server,16392,61440,&q).is_none());
        println!("complete=36 short_receipt=35 tampered_request=refused tampered_response=0 wrong_session=refused authenticated_nonstock=refused");
    }
}
