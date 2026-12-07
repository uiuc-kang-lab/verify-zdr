//! Local experimental integration test. Each case owns a fresh, one-use NK session.
use confined_boundary::{composition, noise_nk, padded_record as codec, records, same_digest, Completion, Gate, RequestDisposition};
use confined_tee::{noise::Primitives, wire};
use sha2::{Digest, Sha256};
use snow::resolvers::DefaultResolver;
use std::{io::{Read, Write}, os::unix::net::UnixStream};
use confined_boundary::effects;
include!("receipt_hash.in");

const REQUEST_CAP: u32 = 63;
const RESPONSE_CAP: u32 = 62; // equal envelope widths exercise crossed record tags.
const ID: [u8; 8] = 42u64.to_be_bytes();
type Channel = noise_nk::Channel<Primitives>;

fn exchange(tx: &mut UnixStream, rx: &mut UnixStream, bytes: &[u8]) -> ([u8; 4], Vec<u8>) {
    exchange_bounded(tx,rx,bytes,65535)
}

fn exchange_bounded(tx: &mut UnixStream, rx: &mut UnixStream, bytes: &[u8], cap:usize) -> ([u8; 4], Vec<u8>) {
    wire::write_frame(tx, bytes, cap).unwrap();
    let mut header = [0; 4];
    rx.read_exact(&mut header).unwrap();
    let mut reader = (&header[..]).chain(rx);
    let received = wire::read_frame(&mut reader, cap).unwrap();
    assert_eq!(received, bytes);
    (header, received)
}

struct Session {
    client: Channel,
    server: Channel,
    local: UnixStream,
    peer: UnixStream,
}
impl Session {
    fn new() -> Self {
        let (mut local, mut peer) = UnixStream::pair().unwrap();
        let primitives = || Primitives::new(Box::new(DefaultResolver)).unwrap();
        let mut responder = primitives();
        let (secret, pinned_public) = responder.keypair().unwrap();
        let binding = Sha256::digest(b"fixed-cap experimental local transport").into();
        let server = noise_nk::responder(responder, secret, &binding);
        let mut first = [0; 48];
        let client = noise_nk::initiate(primitives(), &pinned_public, &binding, &mut first).unwrap();
        let (_, first) = exchange(&mut local, &mut peer, &first);
        let mut second = [0; 48];
        let server = noise_nk::finish_responder(server, &first, &mut second).unwrap();
        let (_, second) = exchange(&mut peer, &mut local, &second);
        Self {client:noise_nk::finish_initiator(client, &second).unwrap(), server, local, peer}
    }
}

fn seal(channel: &mut Channel, plain: &[u8]) -> Vec<u8> {
    let mut cipher = vec![0; plain.len() + 16];
    let n = channel.seal_once(plain, &mut cipher).unwrap();
    assert_eq!(n, cipher.len());
    cipher
}

fn open(channel: &mut Channel, cipher: &[u8]) -> Option<Vec<u8>> {
    let mut plain = vec![0; cipher.len().checked_sub(16)?];
    let n = channel.open_once(cipher, &mut plain).ok()?;
    assert_eq!(n, plain.len());
    Some(plain)
}

fn request(body: &[u8]) -> Vec<u8> {
    let mut record = vec![1];
    record.extend(ID);
    record.extend(body);
    assert!(records::validate_request(&record, REQUEST_CAP as usize));
    record
}

fn response(req: &[u8], body: &[u8], completion: Completion) -> Vec<u8> {
    let mut gate = Gate::new();
    assert!(gate.admit(RequestDisposition::DecryptedAndWellFormed));
    assert!(gate.enter_handler());
    let mut raw = vec![0xa5; 10 + RESPONSE_CAP as usize];
    raw[10..10+body.len()].copy_from_slice(body);
    let n = composition::encode_response(&mut gate,&mut raw,req,completion);
    raw.truncate(n);
    raw
}

fn accepted(opened: &[u8], cap: u32) -> Option<(u8,Vec<u8>)> {
    let record = codec::decode(opened,cap,true)?;
    let status = records::validate_response(&record,&ID,cap as usize)?;
    Some((status,record[10..].to_vec()))
}

fn round_with_caps(prompt: &[u8], body: &[u8], completion: Completion, expected_status: u8, req_cap:u32, rsp_cap:u32) -> [[u8;4];3] {
    let mut s = Session::new();
    let req = request(prompt);
    let outgoing = seal(&mut s.client,&codec::encode(&req,req_cap,false).unwrap());
    let (h1,incoming) = exchange_bounded(&mut s.local,&mut s.peer,&outgoing,4+9+req_cap as usize+16);
    let decoded = codec::decode(&open(&mut s.server,&incoming).unwrap(),req_cap,false).unwrap();
    assert!(records::validate_request(&decoded,req_cap as usize));
    assert_eq!(decoded,req);
    let rsp = response(&decoded,body,completion);
    let encrypted = seal(&mut s.server,&codec::encode(&rsp,rsp_cap,true).unwrap());
    let expected_digest: [u8;32] = Sha256::digest(&encrypted).into();
    let (h2,received) = exchange_bounded(&mut s.peer,&mut s.local,&encrypted,4+10+rsp_cap as usize+16);
    let (status,delivered) = accepted(&open(&mut s.client,&received).unwrap(),rsp_cap).unwrap();
    assert_eq!(status,expected_status);
    assert_eq!(delivered,if status==0 {body} else {&[][..]});
    let digest = <ReceiptHash as effects::Hash>::sha256(&received);
    let (h3,returned) = exchange_bounded(&mut s.local,&mut s.peer,&digest,32);
    let witnessed: [u8;32] = returned.try_into().unwrap();
    assert!(same_digest(&witnessed,&expected_digest));
    // An original-record-sized prefix omits padded ciphertext bytes and the tag.
    let short: [u8;32] = Sha256::digest(&encrypted[..rsp.len()]).into();
    assert!(!same_digest(&witnessed,&short));
    let mut tail = encrypted.clone();
    tail[4+rsp.len()] ^= 1; // encrypted position belonging to the zero padding
    assert!(!same_digest(&witnessed,&Sha256::digest(&tail).into()));
    [h1,h2,h3]
}

fn round(prompt: &[u8], body: &[u8], completion: Completion, expected_status: u8) -> [[u8;4];3] {
    round_with_caps(prompt,body,completion,expected_status,REQUEST_CAP,RESPONSE_CAP)
}

#[test]
fn padded_transport() {
    let short_prompt=b"hi";
    let long_prompt=b"one longer private prompt";
    let first=round(short_prompt,b"yes",Completion::Complete(3),0);
    let long=b"a considerably longer answer";
    for headers in [
        round(long_prompt,long,Completion::Complete(long.len()),0),
        round(b"empty",b"",Completion::Complete(0),0),
        round(b"fail",b"unreleased",Completion::Failed,3),
    ] { assert_eq!(headers,first); }
    let lengths=first.map(u32::from_be_bytes);
    assert_eq!(lengths,[4+9+REQUEST_CAP+16,4+10+RESPONSE_CAP+16,32]);
    println!("PADDED_REPLAY honest=4 headers={},{},{} prompt_sizes={},{} response_sizes=3,{},0,0 statuses=0,0,0,3",lengths[0],lengths[1],lengths[2],short_prompt.len(),long_prompt.len(),long.len());

    let deployed=round_with_caps(b"ok",b"ok",Completion::Complete(2),0,16_392,61_440).map(u32::from_be_bytes);
    assert_eq!(deployed,[16_421,61_470,32]);
    println!("PADDED_REPLAY real_caps=16392,61440 small_bodies=2,2 headers={},{},{}",deployed[0],deployed[1],deployed[2]);

    for mode in ["wrong-id","crossed-request","overstated-length","dirty-tail","truncated-envelope","tampered-tag"] {
        let mut s=Session::new();
        let req=request(b"fixture");
        let mut rsp=response(&req,b"x",Completion::Complete(1));
        if mode=="wrong-id" {rsp[8]^=1;}
        let mut padded=if mode=="crossed-request" {codec::encode(&req,REQUEST_CAP,false).unwrap()}
                       else {codec::encode(&rsp,RESPONSE_CAP,true).unwrap()};
        match mode {
            "overstated-length"=>padded[..4].copy_from_slice(&u32::MAX.to_be_bytes()),
            "dirty-tail"=>*padded.last_mut().unwrap()=1,
            "truncated-envelope"=>{padded.pop();},
            _=>{},
        }
        let mut cipher=seal(&mut s.server,&padded);
        if mode=="tampered-tag" {*cipher.last_mut().unwrap()^=1;}
        let (_,received)=exchange(&mut s.peer,&mut s.local,&cipher);
        let plain=open(&mut s.client,&received);
        if mode=="tampered-tag" {assert!(plain.is_none()); continue;}
        let plain=plain.unwrap();
        assert_eq!(codec::decode(&plain,RESPONSE_CAP,true).is_some(),mode=="wrong-id");
        assert!(accepted(&plain,RESPONSE_CAP).is_none());
    }
    let mut a=Session::new();
    let mut b=Session::new();
    let rsp=response(&request(b"context"),b"private",Completion::Complete(7));
    let cipher=seal(&mut a.server,&codec::encode(&rsp,RESPONSE_CAP,true).unwrap());
    let (_,received)=exchange(&mut a.peer,&mut a.local,&cipher);
    assert!(open(&mut b.client,&received).is_none());
    println!("PADDED_REPLAY rejected=crossed-session,wrong-id,crossed-request,overstated-length,dirty-tail,truncated-envelope,tampered-tag");
}
