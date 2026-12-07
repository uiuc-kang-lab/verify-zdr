#[allow(dead_code)] #[path="../src/bin/recipient_origin/private_ingress.rs"] mod private_ingress;
#[allow(dead_code)] #[path="../src/bin/recipient_origin/completion.rs"] mod completion;
use confined_tee::{channel::{EvidenceVerifier,Error},policy::*};
struct Verifier(VerifiedEvidence);
impl EvidenceVerifier for Verifier {
    fn verify(&mut self,doc:&[u8])->Result<VerifiedEvidence,Error>{
        if doc!=[9] {return Err(Error::Evidence);} Ok(self.0.clone())
    }
}
#[test]
fn completion_needs_matching_epoch_challenge_measurement_service_and_padding() {
    let policy=completion::policy([1;32],[[2;48];3]).unwrap();
    let mut body=vec![0;completion::RESPONSE];
    body[0]=1; body[1..33].fill(3);body[34]=1;body[35]=9;
    let mut v=Verifier(VerifiedEvidence{profile:SecurityProfile{platform:policy.platform.clone(),
        measurement:policy.measurement.clone(),debug:false,application_enclave:false,tcb_status:TcbStatus::AwsManaged},
        report_data:confined_nitro::recipient::completion_binding_v2(&[4;32],&[5;32],&[3;32])});
    assert!(completion::verify(&body,&[4;32],&[5;32],&policy,&mut v).is_ok());
    assert!(completion::verify(&body,&[4;32],&[6;32],&policy,&mut v).is_err());
    assert!(completion::verify(&body,&[6;32],&[5;32],&policy,&mut v).is_err());
    for i in [0,1,34,35,100] {
        body[i]^=1;
        assert!(completion::verify(&body,&[4;32],&[5;32],&policy,&mut v).is_err());
        body[i]^=1;
    }
    v.0.profile.measurement[0]^=1;
    assert!(completion::verify(&body,&[4;32],&[5;32],&policy,&mut v).is_err());
}

#[derive(Clone, Default)]
struct Authority(std::sync::Arc<std::sync::Mutex<Option<Digest>>>);

impl confined_tee::channel::EvidenceProvider for Authority {
    fn evidence(&mut self, binding: Digest) -> Result<Vec<u8>, Error> {
        *self.0.lock().unwrap() = Some(binding);
        Ok(vec![1])
    }
}

impl EvidenceVerifier for Authority {
    fn verify(&mut self, doc: &[u8]) -> Result<VerifiedEvidence, Error> {
        if doc != [1] { return Err(Error::Evidence); }
        Ok(VerifiedEvidence {
            profile: SecurityProfile {
                platform: confined_nitro::config::PLATFORM.into(), measurement: vec![7;32],
                debug: false, application_enclave: false, tcb_status: TcbStatus::AwsManaged,
            },
            report_data: self.0.lock().unwrap().ok_or(Error::Evidence)?,
        })
    }
}

#[test]
fn fixed_receipt_on_delivery_error_and_issuer_error() {
    use confined_nitro::protocol;
    use confined_tee::channel::ResponseStatus;
    use std::{io,os::unix::net::UnixStream};
    for (width, delivered, issued) in [(128,true,true),(129,false,true),(129,true,false),(129,true,true)] {
        let (mut client, mut guest) = UnixStream::pair().unwrap();
        let mut verifier=Authority::default();
        let mut offer_issuer=verifier.clone();
        let task=std::thread::spawn(move || {
            completion::serve(&mut guest,[1;32],&mut offer_issuer,Box::new(snow::resolvers::DefaultResolver),
                |record| {
                    assert_eq!(width,completion::REQUEST);
                    assert_eq!(record,&[42;65]);
                    if delivered {Ok([3;32])} else {Err(io::ErrorKind::BrokenPipe.into())}
                },
                |nonce,epoch,service| {
                    assert!(delivered);
                    assert_eq!((nonce,epoch,service),(&[42;32],&[42;32],&[3;32]));
                    if issued {Ok(vec![9])} else {Err(io::ErrorKind::BrokenPipe.into())}
                }).unwrap();
        });
        let policy=Policy{platform:confined_nitro::config::PLATFORM.into(),measurement:vec![7;32],
                          deployment:completion::identity([1;32])};
        let session=protocol::connect(&mut client,&policy,&mut verifier,Box::new(snow::resolvers::DefaultResolver)).unwrap();
        let result=protocol::request(&mut client,session,&vec![42;width]).unwrap();
        assert_eq!(result.status(),ResponseStatus::Complete);
        assert_eq!(result.body().len(),completion::RESPONSE);
        if width!=completion::REQUEST || !delivered || !issued {
            assert!(result.body().iter().all(|&v|v==0));
        } else {
            assert_eq!(&result.body()[..1], &[1]);
            assert_eq!(&result.body()[1..33], &[3;32]);
            assert_eq!(&result.body()[33..36], &[0,1,9]);
            assert!(result.body()[36..].iter().all(|&v| v==0));
        }
        task.join().unwrap();
    }
}
