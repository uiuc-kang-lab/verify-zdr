// Local transition tests for the production composition routine. The callback
// returns configured public bytes so the four separate return points can be
// observed without generating an attestation or sending encrypted traffic.
use confined_boundary::{
    composition::{self, Failure, Handler, Transport}, Completion, Gate,
};

#[derive(Clone, Copy)]
enum OpenResult { Denied, Full, Short }

struct Calls {
    answer: OpenResult,
    fail_seal: bool,
    record: Vec<u8>,
    opens: Vec<(Vec<u8>,Option<Vec<u8>>)>,
    seals: usize,
}

impl Transport for Calls {
    fn open(&mut self, ciphertext: &[u8], plaintext: &mut [u8]) -> Result<usize,Failure> {
        if matches!(self.answer,OpenResult::Denied) {
            self.opens.push((ciphertext.to_vec(),None));
            return Err(Failure::Crypto);
        }
        let length = if matches!(self.answer,OpenResult::Short) { self.record.len()-1 } else { self.record.len() };
        let accepted = &self.record[..length];
        plaintext[..length].copy_from_slice(accepted);
        self.opens.push((ciphertext.to_vec(),Some(accepted.to_vec())));
        Ok(length)
    }

    fn seal(&mut self, plaintext: &[u8], ciphertext: &mut [u8]) -> Result<usize,Failure> {
        self.seals += 1;
        if self.fail_seal { return Err(Failure::Crypto); }
        let length = plaintext.len()+16;
        ciphertext[..length].fill(0x44);
        Ok(length)
    }
}

#[derive(Default)]
struct HandlerCalls(Vec<Vec<u8>>);
impl Handler for HandlerCalls {
    fn invoke(&mut self, request: &[u8], output: &mut [u8]) -> Completion {
        self.0.push(request.to_vec());
        output[..2].copy_from_slice(b"ok");
        Completion::Complete(2)
    }
}

fn run(version: u8, answer: OpenResult, fail_seal: bool, expected: Result<usize,Failure>,
       accepted: Option<usize>, handler_called: bool) {
    let record = [&[version][..], &[3u8;8], b"hello"].concat();
    let length=record.len();
    let packet=vec![0x71;length+16];
    let mut calls=Calls{answer,fail_seal,record:record.clone(),opens:Vec::new(),seals:0};
    let mut handler=HandlerCalls::default();
    let mut request=vec![0xaa;length];
    let mut response=[0;74];
    let mut encrypted=[0;90];
    let result=composition::serve(&mut Gate::new(),&mut calls,&mut handler,&packet,&mut request,
        &mut response,&mut encrypted,64,64);
    assert_eq!(result,expected);
    assert_eq!(calls.opens, vec![(packet,accepted.map(|n| record[..n].to_vec()))]);
    let bodies=if handler_called {vec![b"hello".to_vec()]} else {Vec::new()};
    assert_eq!(handler.0,bodies);
    assert_eq!(calls.seals,usize::from(handler_called));
}

fn main() {
    run(1,OpenResult::Denied,false,Err(Failure::Crypto),None,false);
    run(1,OpenResult::Short,false,Err(Failure::Protocol),Some(13),false);
    run(0,OpenResult::Full,false,Err(Failure::Protocol),Some(14),false);
    run(1,OpenResult::Full,true,Err(Failure::Crypto),Some(14),true);
    run(1,OpenResult::Full,false,Ok(28),Some(14),true);
    println!("denied short invalid_record seal_failure response_sealed");
}
