mod adapter;
mod native_run;
use native_run::{Entry, Reservation};
use std::collections::BTreeMap;
const SUITE: &str = "Noise_NK_25519_ChaChaPoly_SHA256";

fn pair() -> (snow::TransportState, snow::TransportState) {
    let key = snow::Builder::new(SUITE.parse().unwrap()).generate_keypair().unwrap();
    let mut client = snow::Builder::new(SUITE.parse().unwrap()).remote_public_key(&key.public).unwrap().build_initiator().unwrap();
    let mut server = snow::Builder::new(SUITE.parse().unwrap()).local_private_key(&key.private).unwrap().build_responder().unwrap();
    let mut wire=[0;48];client.write_message(&[],&mut wire).unwrap();server.read_message(&wire,&mut []).unwrap();
    server.write_message(&[],&mut wire).unwrap();client.read_message(&wire,&mut []).unwrap();
    (client.into_transport_mode().unwrap(),server.into_transport_mode().unwrap())
}
fn callback(state:&mut Vec<u8>,record:Option<&[u8]>)->Vec<u8>{
    if let Some(r)=record {state.extend_from_slice(r)}else{state.push(0);}
    state.clone()
}
fn roster()->BTreeMap<usize,Entry<Vec<u8>>>{
    BTreeMap::from([(5,Entry{private:vec![5],callback}),(8,Entry{private:vec![8],callback})])
}
fn main(){
    let id=*b"request1";
    assert!(Reservation::reserve(roster(),17,id,19,false).is_none());
    for padded in [false,true]{
        let reserved=Reservation::reserve(roster(),8,id,19,padded).unwrap();
        let (peer,mut server)=pair();
        let (mut active,request)=reserved.provision(peer,b"hello",12).unwrap();
        let mut plain=vec![0;request.len()-20];
        server.read_message(&request[4..],&mut plain).unwrap();
        let input=if padded{&plain[4..18]}else{plain.as_slice()};
        assert_eq!(input,[&[1u8],id.as_slice(),b"hello"].concat());
        let response=[&[2u8],&input[1..9],&[0],&input[9..]].concat();
        let raw=if padded{let mut raw=(response.len() as u32).to_be_bytes().to_vec();raw.extend(&response);raw.resize(14+19,0);raw}else{response.clone()};
        let mut ct=vec![0;raw.len()+16];server.write_message(&raw,&mut ct).unwrap();
        let mut frame=(ct.len() as u32).to_be_bytes().to_vec();frame.extend(ct);
        assert_eq!(active.call(17,&frame),None);
        assert_eq!(active.call(5,&frame),Some(vec![5,0]));
        assert_eq!(active.private(8),Some(&vec![8]));
        let delivered=[&[8u8],response.as_slice()].concat();
        assert_eq!(active.call(8,&frame),Some(delivered.clone()));
        let repeated=[delivered.as_slice(),&[0]].concat();
        assert_eq!(active.call(8,&frame),Some(repeated));
        assert_eq!(active.private(5),Some(&vec![5,0]));
    }
    println!("2 provisioned NK trials, 2 unrelated calls, 2 authenticated callbacks and 2 spent-channel retries");
}
