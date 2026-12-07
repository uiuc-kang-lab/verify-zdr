mod adapter;
use adapter::Enrolled;
const SUITE: &str = "Noise_NK_25519_ChaChaPoly_SHA256";

fn pair() -> (snow::TransportState, snow::TransportState) {
    let key = snow::Builder::new(SUITE.parse().unwrap()).generate_keypair().unwrap();
    let mut initiator = snow::Builder::new(SUITE.parse().unwrap()).remote_public_key(&key.public).unwrap()
        .build_initiator().unwrap();
    let mut responder = snow::Builder::new(SUITE.parse().unwrap()).local_private_key(&key.private).unwrap()
        .build_responder().unwrap();
    let mut msg = [0; 48];
    initiator.write_message(&[], &mut msg).unwrap();
    responder.read_message(&msg, &mut []).unwrap();
    responder.write_message(&[], &mut msg).unwrap();
    initiator.read_message(&msg, &mut []).unwrap();
    (initiator.into_transport_mode().unwrap(), responder.into_transport_mode().unwrap())
}
fn main() {
    let id = *b"request1";
    let record = [b"\x02".as_slice(), &id, b"\x00result"].concat();
    for padded in [false, true] {
        for case in ["success", "tag", "id", "other_channel", "length", "bad_record", "bad_padding"] {
            if case=="bad_padding" && !padded {continue;}
            let (peer,mut service)=pair();
            let mut content=record.clone();
            if case=="bad_record" {content[9]=255;}
            let plain=if padded {
                let mut raw=(content.len() as u32).to_be_bytes().to_vec();
                raw.extend(content);raw.resize(14+16,0);
                if case=="bad_padding" {*raw.last_mut().unwrap()=1;}
                raw
            } else {content};
            let mut ct=vec![0;plain.len()+16];
            service.write_message(&plain,&mut ct).unwrap();
            if case=="tag"{ct[0]^=1;}
            let mut wire=(ct.len() as u32).to_be_bytes().to_vec();wire.extend(ct);
            if case=="length" {wire[3]^=1;}
            let held=Enrolled{owner:12,local:vec![37,81],transport:if case=="other_channel"{pair().0}else{peer},
                id:if case=="id"{*b"request2"}else{id},cap:16,padded};
            let got=held.receive(&wire,|owner,private,bytes|(owner,private,bytes.to_vec()));
            if case=="success"{assert_eq!(got,Some((12,vec![37,81],record.clone())));}
            else {assert!(got.is_none());}
        }
    }
    println!("2 authenticated callbacks and 11 rejected inputs");
}
