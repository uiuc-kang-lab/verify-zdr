fn main() {
    for mode in ["complete","short","different authenticated request","wrong protected ID"] {
        let mut issuer=TestAuthority{checks:0,issued:None};
        let mut verifier=TestAuthority{checks:0,issued:None};
        let policy=policy();
        let fields=[policy.deployment.executable,policy.deployment.model,policy.deployment.tokenizer,policy.deployment.configuration];
        let expected=confined_boundary::policy::Policy{platform:policy.platform.as_bytes(),measurement:&policy.measurement,deployment:&fields};
        let (q,r)=(16_392,61_440);
        let nonce=[9;32];
        let mut sp=server_primitives(&mut issuer,Box::new(DefaultResolver)).unwrap();
        let start=confined_boundary::server::start(&mut sp,&nonce,&fields,q as u32,r as u32).unwrap();
        let mut offer=vec![0;start.offer_length()];assert!(start.encode(&mut offer));
        let mut first=[0;48];let mut second=[0;48];
        let accepted=confined_boundary::client::approve(&mut client_primitives(&mut verifier,Box::new(DefaultResolver)),expected,&nonce,&offer,&mut first).unwrap();
        let ready=issued::finish(start,&first,&mut second).unwrap();
        let client=accepted.finish(&second).unwrap();
        let mut req=vec![0;q+33];
        let network_body=if mode=="different authenticated request"{b"ZNR1\0\0\0\x02".as_slice()}else{b"ZNR1\0\0\0\x01".as_slice()};
        let pending=client.padded_send(&[0;8],network_body,&mut vec![0;q+9],&mut vec![0;q+13],&mut req).unwrap();
        let mut original=b"\x01\0\0\0\0\0\0\0\0ZNR1\0\0\0\x03private input".to_vec();
        if mode=="wrong protected ID"{original[8]=1;}
        let mut wire=vec![0xa5;r+34];
        let addr=Address{context:4,attempt:7,socket:2};
        let mut handler=Answer{calls:0};
        let mut record=vec![0xa5;r+10];
        let held=confined_boundary::private_return::private_request::publish(addr,ready,pending,&mut handler,&original,&req,
            &mut vec![0;q+13],&mut vec![0;q+9],&mut record,&mut vec![0;r+14],&mut wire);
        assert!(record.iter().all(|&b|b==0));
        assert_eq!(verifier.checks,1);
        if mode=="different authenticated request" || mode=="wrong protected ID" {
            assert!(held.is_none() && wire.iter().all(|&b|b==0));
            assert_eq!(handler.calls,0);
            println!("{mode}: no invocation or published frame");
            continue;
        }
        let limit=if mode=="complete"{36}else{35};
        let mut sink=Sink{bytes:vec![],limit};
        let mut dest=vec![0xa5;r+10];
        let reply=complete_fresh::<_,_,ReceiptHash>(held.unwrap(),addr,&mut sink,&wire,&mut vec![0;r+14],&mut dest);
        let mut receipt=vec![0,0,0,32];receipt.extend_from_slice(&Sha256::digest(&wire[4..]));
        assert_eq!(handler.calls,1); assert_eq!(sink.bytes,&receipt[..limit]);
        if mode=="complete" {
            let m=reply.unwrap();
            assert_eq!(&dest[..10],&[2,0,0,0,0,0,0,0,0,0]);
            assert_eq!(&m[..10],&dest[..10]);assert_eq!(&m[10..],b"answer");
        } else {assert!(reply.is_none() && dest.iter().all(|&x|x==0));}
        println!("{mode}: request={} response={} receipt={} private={}",req.len(),wire.len(),limit,if mode=="complete"{6}else{0});
    }
}
