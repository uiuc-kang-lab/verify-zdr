// All bytes are public fixture data. The provider and channel are deterministic
// test doubles; the service, frame parser, response formatter and handler call run here.
use confined_boundary::{
    composition::{Failure,Handler,Transport},effects::{self,Error,Io},
    handshake::Crypto,interrupted_service_response as attempt,preimage,server::Primitives,Completion,
};

// REUSED_PUBLIC_HANDSHAKE_AND_PROVIDER

struct Channel;
impl Transport for Channel {
    fn open(&mut self, cipher:&[u8], output:&mut[u8])->Result<usize,Failure> {
        if cipher.len()!=output.len()+16 || !cipher.ends_with(&[0x42;16]) {return Err(Failure::Crypto);}
        output.copy_from_slice(&cipher[..output.len()]);
        Ok(output.len())
    }
    fn seal(&mut self, input:&[u8], output:&mut[u8])->Result<usize,Failure> {
        let n=input.len()+16;
        output[..input.len()].copy_from_slice(input);
        output[input.len()..n].fill(0x42);
        Ok(n)
    }
}

#[derive(Default)]
struct Producer(Vec<Vec<u8>>);
impl Handler for Producer {
    fn invoke(&mut self, request:&[u8], output:&mut[u8])->Completion {
        self.0.push(request.to_vec());
        output[..5].copy_from_slice(b"world");
        Completion::Complete(5)
    }
}
fn frame(payload:&[u8])->Vec<u8> {[(payload.len() as u32).to_be_bytes().as_slice(),payload].concat()}
struct Link {
    input:Vec<u8>, cursor:usize, output:Vec<u8>, flushes:Vec<usize>,
    response_cut:usize, response_start:usize, flush_response:bool,
}
impl Io for Link {
    fn read_exact(&mut self, bytes:&mut[u8])->bool {
        let count=bytes.len().min(self.input.len()-self.cursor);
        bytes[..count].copy_from_slice(&self.input[self.cursor..self.cursor+count]);
        self.cursor+=count;
        count==bytes.len()
    }
    fn write_all(&mut self, bytes:&[u8])->bool {
        let remaining=if self.flushes.len()==2 {
            self.response_cut.saturating_sub(self.output.len()-self.response_start)
        }else{usize::MAX};
        let count=remaining.min(bytes.len());
        self.output.extend_from_slice(&bytes[..count]);
        count==bytes.len()
    }
    fn flush(&mut self)->bool {
        if self.flushes.len()==2 && !self.flush_response {return false;}
        self.flushes.push(self.output.len());
        if self.flushes.len()==2 {self.response_start=self.output.len();}
        true
    }
}
#[derive(Debug,PartialEq,Eq)]
struct ResultView {result:Result<(),Error>, sent:Vec<u8>, cursor:usize, flushes:Vec<usize>, calls:Vec<Vec<u8>>}

fn run(wrapper:bool,input:&[u8],cut:usize,flush:bool)->ResultView {
    let mut link=Link{input:input.to_vec(),cursor:0,output:vec![],flushes:vec![],response_cut:cut,response_start:0,flush_response:flush};
    let mut handler=Producer::default();
    let mut dep=[[0x43;32];4];dep[3]=Provider::sha256(&preimage::configuration(64,64));
    let mut p=Provider(Mode::Ordinary);
    let mut offer=vec![0u8;16560];let mut cipher_in=vec![0u8;61466];
    let mut request=[0u8;73];let mut response=[0u8;74];let mut cipher_out=[0u8;90];
    let report=if wrapper {
        attempt::serve(&mut link,&mut p,&mut handler,&dep,64,64,&mut offer,&mut cipher_in,&mut request,&mut response,&mut cipher_out).into_report()
    }else{
        effects::serve(&mut link,&mut p,&mut handler,&dep,64,64,&mut offer,&mut cipher_in,&mut request,&mut response,&mut cipher_out)
    };
    ResultView{result:report.result,sent:link.output,cursor:link.cursor,flushes:link.flushes,calls:handler.0}
}

fn check(input:&[u8], start:usize, cut:usize, flush:bool, expected:&[u8], consumed:usize, result:Result<(),Error>, committed:usize) {
    let view=run(true,input,cut,flush);
    assert_eq!(view,run(false,input,cut,flush));
    assert_eq!(view.result,result);
    assert_eq!(view.calls,[b"hello".to_vec()]);
    assert_eq!(view.cursor,start+consumed);
    assert_eq!(view.flushes.len(),committed);
    assert_eq!(&view.sent[view.flushes[1]..],expected);
    if committed==3 {assert_eq!(view.flushes[2],view.sent.len());}
}

fn main(){
    let id=[0x38u8;8];
    let incoming=[&[1u8][..],&id,b"hello",&[0x42;16]].concat();
    let cipher=[&[2u8][..],&id,&[0],b"world",&[0x42;16]].concat();
    let before=[frame(&[0x17;32]),frame(&[0x17;48]),frame(&incoming)].concat();
    let full=frame(&cipher);let good_receipt=frame(&Provider::sha256(&cipher));
    let input=[before.as_slice(),&good_receipt].concat();
    for n in 0..full.len() {
        check(&input,before.len(),n,true,&full[..n],0,Err(Error::Io),2);
    }
    check(&input,before.len(),full.len(),false,&full,0,Err(Error::Io),2);
    for n in 0..good_receipt.len() {
        check(&input[..before.len()+n],before.len(),full.len(),true,&full,n,Err(Error::Io),3);
    }
    for tail in [vec![0,0,0,0],vec![0,0,0,33],frame(&[1]),frame(&[0x61;32])] {
        let invalid=[before.as_slice(),&tail].concat();
        check(&invalid,before.len(),full.len(),true,&full,tail.len(),Err(Error::Protocol),3);
    }
    check(&input,before.len(),full.len(),true,&full,good_receipt.len(),Ok(()),3);
    let early=run(true,&[],0,true);
    assert_eq!(early,run(false,&[],0,true));
    assert_eq!(early.result,Err(Error::Io));assert!(early.calls.is_empty() && early.sent.is_empty() && early.flushes.is_empty());
    println!("response_write_prefixes={} full_write_failed_flush=1 receipt_read_prefixes={} malformed_or_wrong=4 confirmed=1 early=1",full.len(),good_receipt.len());
}
