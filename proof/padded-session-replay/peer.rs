use confined_boundary::{client::ReadResult, confirmed, issued, stream::Checked, Completion, composition::Handler};
use confined_tee::channel::server_primitives;
use std::{io::Write,net::Shutdown};
include!("stream_adapter.in");

// Count actual socket transfers. Two cases inject a flush failure or close
// the writing half after a strict prefix of the ordinary service response.
struct PeerIo<'a> {
    socket:&'a mut UnixStream, fail_flush:bool, write_limit:Option<usize>, received:usize, sent:usize,
}
impl Read for PeerIo<'_> {
    fn read(&mut self,b:&mut[u8])->io::Result<usize> {
        let n=self.socket.read(b)?;
        self.received+=n;
        Ok(n)
    }
}
impl Write for PeerIo<'_> {
    fn write(&mut self,b:&[u8])->io::Result<usize> {
        let mut size=b.len();
        if let Some(cap)=self.write_limit {
            if self.sent==cap {return Err(io::ErrorKind::BrokenPipe.into());}
            size=size.min(cap-self.sent);
        }
        let n=self.socket.write(&b[..size])?;
        self.sent+=n;
        if self.write_limit==Some(self.sent) {self.socket.shutdown(Shutdown::Write)?;}
        Ok(n)
    }
    fn flush(&mut self)->io::Result<()> {
        if self.fail_flush {Err(io::Error::other("fixture flush error"))} else {self.socket.flush()}
    }
}

struct FixtureHandler<'a> { prompt:&'a [u8], result:&'a [u8], cancelled:bool, calls:usize }
impl Handler for FixtureHandler<'_> {
    fn invoke(&mut self,request:&[u8],output:&mut[u8])->Completion {
        assert_eq!(request,self.prompt);
        self.calls+=1;
        output[..self.result.len()].copy_from_slice(self.result);
        if self.cancelled {Completion::Cancelled} else {Completion::Complete(self.result.len())}
    }
}

fn main() {
    let role=env::args().nth(1).unwrap();
    let mut sock=UnixStream::from(io::stdin().as_fd().try_clone_to_owned().unwrap());
    sock.set_read_timeout(Some(Duration::from_secs(600))).unwrap();
    let mut auth=TestAuthority{checks:0,issued:None};
    let scenario=env::args().nth(2).unwrap();
    let model_run=scenario=="model";
    let mut policy=policy();
    if model_run {
        policy.deployment.model=confined_nitro::config::hex(&env::var("MODEL_SHA256").unwrap()).unwrap();
        policy.deployment.tokenizer=confined_nitro::config::hex(&env::var("TOKENIZER_SHA256").unwrap()).unwrap();
    }
    let (q,r)=(CHANNEL.max_request_bytes as usize,CHANNEL.max_response_bytes as usize);
    let mut request=vec![0;q+33];
    let mut response=vec![0;r+34];
    let mut qs=vec![0;q+13];
    let mut rs=vec![0;r+14];
    let id=[0u8;8];
    let cancelled=scenario=="cancelled";
    let prompt:&[u8]=if model_run {b"ZNR1\0\0\0\x08What is 2 + 2?"} else if cancelled {b"x"} else {b"test input"};
    let answer:&[u8]=if model_run {b"2 + 2 = 4."} else if cancelled {b"partial result"} else {b"test output"};
    if role=="client" {
        let approved=protocol::connect(&mut sock,&policy,&mut auth,Box::new(DefaultResolver)).unwrap().into_established();
        assert_eq!(auth.checks,1);
        let pending=approved.padded_send(&id,prompt,&mut vec![0;q+9],&mut qs,&mut request).unwrap();
        if scenario=="request-prefix" {
            sock.write_all(&request[..3]).unwrap();
            sock.shutdown(Shutdown::Write).unwrap();
            let mut reply=Vec::new();
            sock.read_to_end(&mut reply).unwrap();
            assert!(reply.is_empty());
            println!("request_prefix_client sent=3 response=0");
            return;
        }
        sock.write_all(&request).unwrap();
        let fail_flush=scenario=="flush-error";
        let short_receipt=scenario=="receipt-prefix";
        let mut sink=PeerIo{socket:&mut sock,fail_flush,write_limit:short_receipt.then_some(35),received:0,sent:0};
        let mut dest=vec![0xa5;r+10];
        rs.fill(0xa5);
        let result=pending.read_and_deliver::<_,ReceiptHash>(&mut Checked::new(StreamIo(&mut sink)),
            &mut response,&mut rs,&mut dest);
        assert!(rs.iter().chain(qs.iter()).all(|b|*b==0));
        if scenario=="response-prefix" {
            assert!(matches!(result,ReadResult::Stopped));
            assert!(dest.iter().all(|b|*b==0));
            assert_eq!((sink.received+1,sink.sent),(response.len(),0));
            let received=sink.received;
            sock.shutdown(Shutdown::Write).unwrap();
            println!("response_prefix_client received={} release=none",received);
            return;
        }
        if short_receipt {
            assert!(matches!(result,ReadResult::Undelivered));
            assert!(dest.iter().all(|b|*b==0));
            assert_eq!((sink.received,sink.sent),(response.len(),35));
            println!("receipt_prefix_client received={} sent=35 release=none",response.len());
            return;
        }
        assert_eq!((sink.received,sink.sent),(response.len(),36));
        if fail_flush {
            assert!(matches!(result,ReadResult::Undelivered) && dest.iter().all(|b|*b==0));
            println!("flush_error_client request={} response={} output_cleared",request.len(),response.len());
        } else if cancelled {
            assert!(matches!(result,ReadResult::Delivered(2,10)));
            assert!(dest[10..].iter().all(|b|*b==0));
            println!("cancelled_client request={} response={} receipt=36 answer=0",request.len(),response.len());
        } else {
            let ReadResult::Delivered(0,n)=result else {panic!("clean response was not delivered");};
            assert_eq!(&dest[10..n],answer);
            println!("authenticated_client request={} response={} receipt=36 answer={}",request.len(),response.len(),n-10);
        }
    } else {
        let nonce:[u8;32]=wire::read_frame(&mut sock,32).unwrap().try_into().unwrap();
        let fields=[policy.deployment.executable,policy.deployment.model,policy.deployment.tokenizer,policy.deployment.configuration];
        let mut primitives=server_primitives(&mut auth,Box::new(DefaultResolver)).unwrap();
        let started=confined_boundary::server::start(&mut primitives,&nonce,&fields,q as u32,r as u32).unwrap();
        let mut offer=vec![0;started.offer_length()];
        assert!(started.encode(&mut offer));
        wire::write_frame(&mut sock,&offer,confined_tee::channel::MAX_OFFER_BYTES).unwrap();
        let first=wire::read_frame(&mut sock,48).unwrap();
        let mut second=[0;48];
        let ready=issued::finish(started,&first,&mut second).unwrap();
        wire::write_frame(&mut sock,&second,48).unwrap();
        let mut producer=FixtureHandler{prompt,result:answer,cancelled,calls:0};
        let write_limit=(scenario=="response-prefix").then_some(response.len()-1);
        let mut stream=PeerIo{socket:&mut sock,fail_flush:false,write_limit,received:0,sent:0};
        let mut dest=vec![0xa5;q+9];
        let mut record=vec![0xa5;r+10];
        qs.fill(0xa5); rs.fill(0xa5); response.fill(0xa5);
        let mut checked=Checked::new(StreamIo(&mut stream));
        let outcome=if model_run {
            let weights=fs::read(env::var("ZDR_WEIGHTS").unwrap()).unwrap();
            assert_eq!(&Sha256::digest(&weights)[..],&policy.deployment.model);
            assert_eq!(confined_nitro::inference::tokenizer_digest(),policy.deployment.tokenizer);
            let mut workspace=confined_nitro::inference::Workspace::new().unwrap();
            let mut model=workspace.producer(&weights,||false).unwrap();
            ready.serve::<_,_,ReceiptHash>(&mut checked,&mut model,&mut request,&mut qs,&mut dest,&mut record,&mut rs,&mut response)
        } else {
            ready.serve::<_,_,ReceiptHash>(&mut checked,&mut producer,&mut request,&mut qs,&mut dest,&mut record,&mut rs,&mut response)
        };
        assert!(qs.iter().chain(rs.iter()).chain(dest.iter()).chain(record.iter()).all(|&b|b==0));
        assert!(auth.issued.is_some());
        if scenario=="request-prefix" {
            assert!(matches!(outcome,issued::ServiceResult::ShortRead));
            assert_eq!((stream.received,stream.sent,producer.calls),(3,0,0));
            assert!(response.iter().all(|&b|b==0));
            sock.shutdown(Shutdown::Write).unwrap();
            println!("request_prefix_server received=3 handler_calls=0 response=0");
        } else if scenario=="response-prefix" {
            assert!(matches!(outcome,issued::ServiceResult::Sent(confirmed::Result::WriteFailed)));
            assert_eq!((stream.received,stream.sent,producer.calls),(request.len(),response.len()-1,1));
            let mut receipt=Vec::new();
            sock.read_to_end(&mut receipt).unwrap();
            assert!(receipt.is_empty());
            println!("response_prefix_server sent={} receipt=0",response.len()-1);
        } else if scenario=="receipt-prefix" {
            assert!(matches!(outcome,issued::ServiceResult::Sent(confirmed::Result::ReceiptRejected)));
            assert_eq!((stream.received,stream.sent,producer.calls),(request.len()+35,response.len(),1));
            assert_eq!(response[..4],((response.len()-4) as u32).to_be_bytes());
            println!("receipt_prefix_server request={} response={} received_receipt=35 rejected",request.len(),stream.sent);
        } else {
            assert!(matches!(outcome,issued::ServiceResult::Sent(confirmed::Result::Confirmed)));
            assert_eq!((stream.received,stream.sent),(request.len()+36,response.len()));
            if !model_run {assert_eq!(producer.calls,1);}
            println!("issued_server request={} response={} receipt=36 confirmed",request.len(),response.len());
        }
    }
}
