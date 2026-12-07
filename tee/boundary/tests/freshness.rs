use confined_boundary::{composition::{Failure,Transport},freshness::{Guarded,Nonces}};
use std::{cell::RefCell,rc::Rc};

#[derive(Default)]
struct Calls { sends:usize,receives:usize }
struct Primitive {
    calls:Rc<RefCell<Calls>>,send:u64,receive:u64,fail_send:bool,fail_receive:bool,
}
impl Nonces for Primitive {
    fn sending_nonce(&self)->u64 { self.send }
    fn receiving_nonce(&self)->u64 { self.receive }
    fn decrypt(&mut self,input:&[u8],out:&mut[u8])->Result<usize,Failure> { self.open(input,out) }
    fn encrypt(&mut self,input:&[u8],out:&mut[u8])->Result<usize,Failure> { self.seal(input,out) }
}
impl Transport for Primitive {
    fn open(&mut self,_:&[u8],out:&mut[u8])->Result<usize,Failure> {
        self.calls.borrow_mut().receives+=1;
        if self.fail_receive { return Err(Failure::Crypto); }
        self.receive+=1;
        out.fill(7);
        Ok(out.len())
    }
    fn seal(&mut self,_:&[u8],out:&mut[u8])->Result<usize,Failure> {
        self.calls.borrow_mut().sends+=1;
        if self.fail_send { return Err(Failure::Crypto); }
        self.send+=1;
        out.fill(9);
        Ok(out.len())
    }
}
fn primitive()->(Primitive,Rc<RefCell<Calls>>) {
    let calls=Rc::new(RefCell::new(Calls::default()));
    (Primitive {calls:calls.clone(),send:0,receive:0,fail_send:false,fail_receive:false},calls)
}

#[test]
fn completed_transport_rejects_noninitial_nonce_before_any_crypto() {
    for direction in [false,true] {
        let (mut raw,calls)=primitive();
        if direction { raw.send=1; } else { raw.receive=u64::MAX; }
        assert!(Guarded::new(raw).is_none());
        assert_eq!((calls.borrow().sends,calls.borrow().receives),(0,0));
    }
}

#[test]
fn each_direction_has_one_operation_and_repetition_burns_both() {
    let (raw,calls)=primitive();
    let mut transport=Guarded::new(raw).unwrap();
    let mut bytes=[0;32];
    assert!(transport.seal(b"current request",&mut bytes).is_ok());
    assert!(transport.open(b"current response",&mut bytes).is_ok());
    assert!(transport.seal(b"repeated request",&mut bytes).is_err());
    assert!(transport.open(b"repeated response",&mut bytes).is_err());
    assert_eq!((calls.borrow().sends,calls.borrow().receives),(1,1));
}

#[test]
fn failed_primitive_cannot_retry_or_use_the_opposite_direction() {
    for sending in [false,true] {
        let (mut raw,calls)=primitive();
        raw.fail_send=sending;
        raw.fail_receive=!sending;
        let mut transport=Guarded::new(raw).unwrap();
        let mut bytes=[0;32];
        if sending { assert!(transport.seal(b"first",&mut bytes).is_err()); }
        else { assert!(transport.open(b"first",&mut bytes).is_err()); }
        assert!(transport.open(b"retry",&mut bytes).is_err());
        assert!(transport.seal(b"retry",&mut bytes).is_err());
        assert_eq!((calls.borrow().sends,calls.borrow().receives),if sending {(1,0)} else {(0,1)});
    }
}
