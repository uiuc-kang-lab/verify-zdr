// Real NK peers over two local Linux pipes. The evidence provider returns its
// binding as a marker and is deliberately confined to this comparison.
use confined_boundary::{effects::{Io, measured_prelude::{provision, dummy_epoch}}, length_dummy::{self as dummy,Role}, noise_nk, offer};
use confined_tee::{channel::{self, EvidenceProvider, ServiceConfig}, noise, policy::DeploymentIdentity};
use snow::resolvers::DefaultResolver;
use std::io::{self, pipe, PipeReader, PipeWriter, Read, Write};
use std::thread;
struct Wire {reader:PipeReader,writer:Option<PipeWriter>}
impl Read for Wire {
    fn read(&mut self,b:&mut[u8])->io::Result<usize> {self.reader.read(b)}
}
impl Write for Wire {
    fn write(&mut self,b:&[u8])->io::Result<usize> {self.writer.as_mut().unwrap().write(b)}
    fn flush(&mut self)->io::Result<()> {self.writer.as_mut().unwrap().flush()}
}
fn pair()->(Wire,Wire) {
    let (left_read,right_write)=pipe().unwrap();
    let (right_read,left_write)=pipe().unwrap();
    (Wire{reader:left_read,writer:Some(left_write)},Wire{reader:right_read,writer:Some(right_write)})
}


struct Issuer(usize);
impl EvidenceProvider for Issuer {
    fn evidence(&mut self,binding:[u8;32])->Result<Vec<u8>,channel::Error> {
        self.0+=1; Ok(binding.to_vec())
    }
}
struct Peer {socket:Wire, flushes:usize, cut:Option<usize>, emitted:Vec<u8>, attempted:Vec<u8>}
impl Io for Peer {
    fn read_exact(&mut self,dst:&mut[u8])->bool { self.socket.read_exact(dst).is_ok() }
    fn write_all(&mut self,src:&[u8])->bool {
        let delivered = if self.flushes>=2 {self.cut.unwrap_or(src.len()).min(src.len())} else {src.len()};
        if self.flushes>=2 {self.attempted.extend_from_slice(src);}
        if self.socket.write_all(&src[..delivered]).is_err() {return false;}
        if self.flushes>=2 {self.emitted.extend_from_slice(&src[..delivered]);}
        delivered==src.len()
    }
    fn flush(&mut self)->bool {self.flushes+=1; self.socket.flush().is_ok()}
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Case<'a> { Good, CrossEpoch(&'a [u8]), Cut(usize), OtherId, OtherBody, InvalidTag, OversizedRequest, OversizedResponse, TruncatedInput }

fn write_frame(sock:&mut Wire,data:&[u8]) {
    sock.write_all(&(data.len() as u32).to_be_bytes()).unwrap();
    sock.write_all(data).unwrap();
}
fn read_frame(sock:&mut Wire)->Vec<u8> {
    let mut header=[0;4];sock.read_exact(&mut header).unwrap();
    let n=u32::from_be_bytes(header) as usize;
    assert!(n<=16560);
    let mut buf=vec![0;n];sock.read_exact(&mut buf).unwrap();buf
}

fn session(case:Case, request_limit:u32,response_limit:u32,body:usize)->(usize,Vec<u8>) {
    let cfg=ServiceConfig{max_request_bytes:request_limit,max_response_bytes:response_limit};
    let deploy=[[8;32],[11;32],[19;32],cfg.digest()];
    let id=DeploymentIdentity{executable:deploy[0],model:deploy[1],tokenizer:deploy[2],configuration:deploy[3]};
    let (mut client,socket)=pair();
    let cut=match case {Case::Cut(n)=>Some(n),_=>None};
    let server=thread::spawn(move || {
        let mut issuer=Issuer(0);
        let resolver=Box::new(DefaultResolver);
        let provider=channel::server_primitives(&mut issuer,resolver).unwrap();
        let epoch=provision(provider,deploy,request_limit,response_limit);
        let mut io=Peer{socket,flushes:0,cut,emitted:vec![],attempted:vec![]};
        let ready=dummy_epoch::start(epoch,&mut io).result.unwrap();
        let answer=dummy_epoch::answer(ready,&mut io,body);
        assert_eq!(issuer.0,1);
        (answer.is_ok(), io.emitted, io.attempted)
    });
    let nonce=[0x25;32]; write_frame(&mut client,&nonce);
    let raw=read_frame(&mut client);
    let offer=offer::decode(&raw).unwrap();
    let binding=channel::report_binding(&nonce,&offer.key,&id);
    assert_eq!(offer.evidence,binding);
    assert_eq!(offer.deployment,deploy);
    assert_eq!((offer.max_request,offer.max_response),(request_limit,response_limit));
    let primitive=noise::Primitives::new(Box::new(DefaultResolver)).unwrap();
    let mut first=[0;48];
    let init=noise_nk::initiate(primitive,&offer.key,&binding,&mut first).unwrap();
    write_frame(&mut client,&first);
    let second=read_frame(&mut client);
    let mut transport=noise_nk::finish_initiator(init,&second).unwrap();
    let mut frame=vec![0u8;4+25+request_limit as usize];
    match case {
        Case::CrossEpoch(packet) => client.write_all(packet).unwrap(),
        Case::OversizedResponse => {},
        Case::OversizedRequest => {
            client.write_all(&(request_limit+26).to_be_bytes()).unwrap();
        }
        Case::TruncatedInput => {
            client.write_all(&[0,0]).unwrap();drop(client.writer.take());
        }
        Case::OtherId | Case::OtherBody => {
            let mut plaintext=dummy::from_length(Role::Request,request_limit as usize+9);
            let index=if case==Case::OtherId {1} else {17};
            plaintext[index]^=1;
            let mut ciphertext=vec![0;plaintext.len()+16];
            transport.seal_once(&plaintext,&mut ciphertext).unwrap();
            write_frame(&mut client,&ciphertext);
        }
        _ => {
            let length=frame.len()-4;
            let n=dummy::send(Role::Request,&mut transport,length,&mut frame).unwrap();
            if case==Case::InvalidTag {frame[n-1]^=1;}
            client.write_all(&frame).unwrap();
        }
    }
    let mut received=vec![];client.read_to_end(&mut received).unwrap();
    let (ok,written,attempted)=server.join().unwrap();
    assert_eq!(written,received);
    match case {
        Case::Good | Case::Cut(_) => {
            assert_eq!(ok,case==Case::Good);
            let delivered=match case {Case::Cut(n)=>n,_=>body+30};
            assert_eq!(received,attempted[..delivered]);
            assert_eq!(attempted.len(),body+30);
            assert_eq!(attempted[..4],((body+26) as u32).to_be_bytes());
            let mut plain=vec![0;body+10]; let n=transport.open_once(&attempted[4..],&mut plain).unwrap();
            let mut expected=vec![0u8;10];expected[0]=2; expected.resize(body+10,b' ');
            assert_eq!(plain,expected);assert_eq!(n,expected.len());
        }
        _ => { assert!(!ok);assert!(received.is_empty() && attempted.is_empty()); }
    }
    (received.len(),frame)
}

fn main() {
    let mut calls=0;
    let mut bytes=0;
    let (initial,earlier)=session(Case::Good,64,61440,0);
    bytes+=initial;calls+=1;
    for body in [1,15,16,31,63,64,65,255,4096,61440] {
        bytes+=session(Case::Good, if body==61440 {61440} else {64},61440,body).0; calls+=1;
    }
    for case in [Case::Cut(0),Case::Cut(1),Case::Cut(3),Case::Cut(4),Case::Cut(23),Case::Cut(93),
                 Case::OtherId,Case::OtherBody,Case::InvalidTag,Case::CrossEpoch(&earlier),Case::OversizedRequest,
                 Case::OversizedResponse,Case::TruncatedInput] {
        bytes+=session(case,64,64,if case==Case::OversizedResponse {65} else {64}).0;calls+=1;
    }
    println!("{calls} measured handshake sessions, {bytes} application bytes delivered");
}
