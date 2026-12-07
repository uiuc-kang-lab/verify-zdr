use confined_boundary::crypto_bridge::{self, InPlace};

#[derive(Debug, PartialEq)]
enum Event {
    Encrypt(Vec<u8>),
    Decrypt(Vec<u8>),
    Wipe(Vec<u8>),
}
#[derive(Default)]
struct Recording {
    calls: Vec<Event>,
    reject: bool,
}
impl InPlace for Recording {
    fn encrypt(&mut self, key: &[u8;32], nonce:u64, ad:&[u8], bytes:&mut[u8], len:usize) {
        assert_eq!(key,&[9;32]); assert_eq!(nonce,23); assert_eq!(ad,&[4;7]);
        assert_eq!(bytes.len(),len+16);
        self.calls.push(Event::Encrypt(bytes[..len].to_vec()));
        for byte in &mut bytes[..len] {*byte^=0xa5;}
        bytes[len..].fill(0x17);
    }
    fn decrypt(&mut self,key:&[u8;32],nonce:u64,ad:&[u8],bytes:&mut[u8])->Option<usize> {
        assert_eq!(key,&[9;32]); assert_eq!(nonce,23); assert_eq!(ad,&[4;7]);
        self.calls.push(Event::Decrypt(bytes.to_vec()));
        if self.reject {
            // The native failure contract permits arbitrary staging changes.
            bytes.fill(0xdd);
            return None;
        }
        let n=bytes.len()-16;
        for byte in &mut bytes[..n] {*byte^=0xa5;}
        Some(n)
    }
    fn wipe(&mut self,bytes:&mut[u8]) {
        self.calls.push(Event::Wipe(bytes.to_vec()));
        bytes.fill(0);
    }
}

#[test]
fn checked_bridge_preserves_prefix_tail_and_wipes_full_staging_after_success() {
    for len in [0,1,16,63,64,65,65519] {
        let plain=vec![0x42;len];
        let mut wire=vec![0x88;len+16+7];
        let mut backend=Recording::default();
        assert_eq!(crypto_bridge::seal(&mut backend,&[9;32],23,&[4;7],&plain,&mut wire),Some(len+16));
        assert_eq!(&wire[..len],vec![0x42^0xa5;len]);
        assert_eq!(&wire[len..len+16],&[0x17;16]);
        assert_eq!(&wire[len+16..],&[0x88;7]);
        assert_eq!(backend.calls,vec![Event::Encrypt(plain.clone())]);
        backend.calls.clear();
        let mut out=vec![0x99;len+9];
        assert_eq!(crypto_bridge::open(&mut backend,&[9;32],23,&[4;7],&wire[..len+16],&mut out),Some(len));
        assert_eq!(&out[..len],&plain);
        assert_eq!(&out[len..],&[0x99;9]);
        let mut staging=plain;staging.extend([0x17;16]);
        assert_eq!(backend.calls,vec![Event::Decrypt(wire[..len+16].to_vec()),Event::Wipe(staging)]);
    }
}

#[test]
fn checked_bridge_capacity_rejection_calls_no_cipher() {
    for len in [0,1,65519,65520] {
        let plain=vec![1;len];
        let mut backend=Recording::default();
        let mut out=vec![0x77;len+15];
        let before=out.clone();
        assert_eq!(crypto_bridge::seal(&mut backend,&[9;32],23,&[4;7],&plain,&mut out),None);
        assert_eq!(out,before);assert!(backend.calls.is_empty());
    }
    for (len,capacity) in [(0,0),(15,16),(17,0),(65535,65518),(65536,65536)] {
        let cipher=vec![1;len];let mut out=vec![0x77;capacity];let mut backend=Recording::default();
        assert_eq!(crypto_bridge::open(&mut backend,&[9;32],23,&[4;7],&cipher,&mut out),None);
        assert_eq!(out,vec![0;capacity]);
        assert_eq!(backend.calls,vec![Event::Wipe(vec![0x77;capacity])]);
    }
}

#[test]
fn checked_bridge_failure_wipes_staging_before_output() {
    let mut backend=Recording {reject:true,..Recording::default()};
    let cipher=vec![0x11;81];let mut out=vec![0x77;73];
    assert_eq!(crypto_bridge::open(&mut backend,&[9;32],23,&[4;7],&cipher,&mut out),None);
    assert_eq!(out,vec![0;73]);
    assert_eq!(backend.calls,vec![Event::Decrypt(cipher),Event::Wipe(vec![0xdd;81]),Event::Wipe(vec![0x77;73])]);
}
