//! Round trips with the production resolver adapter and the compiled verified sender.
#![allow(dead_code)]
#[path="../../tee/src/memory.rs"] mod memory;
#[path="../../tee/src/noise.rs"] mod noise;

use confined_boundary::{noise_nk::{self,Primitives as _,Secret as _},records};
use length_dummy::{Role,send};
use snow::resolvers::DefaultResolver;

fn resolver() -> noise::Primitives {
    noise::Primitives::new(Box::new(DefaultResolver)).unwrap()
}

// Written as byte strings, independently of the generator's per-offset match.
fn expected(role: Role,n: usize) -> Vec<u8> {
    let mut v = match role {
        Role::Request => b"\x01\0\0\0\0\0\0\0\0ZNR1\0\0\0\x01".to_vec(),
        Role::Response => b"\x02\0\0\0\0\0\0\0\0\0".to_vec(),
    };
    v.resize(n,b' ');
    v
}

fn main() {
    let sizes = [0,1,2,7,8,9,10,11,15,16,17,18,31,32,33,63,64,65,255,256,257,
                 2048,4096,16384,16385,65518,65519];
    let mut wrong_id_rejections = 0;
    let mut receipts = 0;
    for (i,request) in sizes.into_iter().enumerate() {
        let secret = noise::Secret::from_bytes(&[0x31;32]);
        let mut bob = resolver();
        let public = bob.public(&secret);
        let binding = [i as u8;32];
        let mut first = [0;48];
        let mut second = [0;48];
        let init = noise_nk::initiate(resolver(),&public,&binding,&mut first).unwrap();
        let resp = noise_nk::responder(bob,secret,&binding);
        let mut server = noise_nk::finish_responder(resp,&first,&mut second).unwrap();
        let mut client = noise_nk::finish_initiator(init,&second).unwrap();
        let response = sizes[sizes.len()-1-i];
        for (role,n) in [(Role::Request,request),(Role::Response,response)] {
            let (enc,dec) = match role {
                Role::Request => (&mut client,&mut server),
                Role::Response => (&mut server,&mut client),
            };
            let cipher_len = n+16;
            let end = 4+cipher_len;
            let mut frame = vec![0x55;end+11];
            assert_eq!(send(role,enc,cipher_len,&mut frame).ok(),Some(end));
            assert_eq!(frame[..4],(cipher_len as u32).to_be_bytes());
            assert_eq!(frame[end..],[0x55;11]);
            let mut recovered = vec![0x75;n+7];
            assert_eq!(dec.open_once(&frame[4..end],&mut recovered).ok(),Some(n));
            assert_eq!(recovered[..n],expected(role,n));
            assert_eq!(recovered[n..],[0x75;7]);
            let plain = &recovered[..n];
            match role {
                Role::Request => {
                    assert_eq!(records::validate_request(plain,65519),n>=9);
                    if n>=9 {
                        assert_eq!(records::inference_tokens(&plain[9..],65519,1),(n>=17).then_some(1));
                    }
                }
                Role::Response => {
                    assert_eq!(records::validate_response(plain,&[0;8],65519),(n>=10).then_some(0));
                    assert_eq!(records::validate_response(plain,&[1;8],65519),None);
                    if n>=10 {wrong_id_rejections+=1;}
                    let mut p=resolver();
                    let digest=p.hash(&frame[4..end],&[]);
                    let mut receipt=vec![0;36];
                    confined_boundary::offer::write_word(&mut receipt,0,32);
                    receipt[4..].copy_from_slice(digest.bytes());
                    use sha2::{Digest,Sha256};
                    let raw=Sha256::digest(&frame[4..end]);
                    assert_eq!(receipt,[&[0,0,0,32][..],raw.as_slice()].concat());
                    receipts+=1;
                }
            }
        }
        // Replays must be tested after both opens so poisoning is observable
        // separately on each of the completed channels.
        for (role,ch,n) in [(Role::Request,&mut client,request),(Role::Response,&mut server,response)] {
            let mut out=vec![0x43;n+24];
            assert!(send(role,ch,n+16,&mut out).is_err());
            assert!(out.iter().all(|&x| x==0x43));
        }
    }
    println!("{{\"handshakes\":{},\"round_trips\":{},\"rejected_replays\":{},\"wrong_id_rejections\":{},\"receipt_digests\":{}}}",
             sizes.len(),2*sizes.len(),2*sizes.len(),wrong_id_rejections,receipts);
}
