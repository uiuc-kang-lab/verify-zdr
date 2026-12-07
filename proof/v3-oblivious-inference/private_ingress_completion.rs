//! Caller-scoped private ingress with a fixed-size encrypted completion envelope.
use confined_nitro::{protocol, recipient};
use confined_tee::{channel::{EvidenceProvider, EvidenceVerifier}, policy::{DeploymentIdentity, Policy}};
use sha2::{Digest, Sha256};
use snow::resolvers::BoxedCryptoResolver;
use std::io::{self,Read,Write};

pub const PORT:u32 = 5123;
pub const RECORD:usize = 65;
pub const REQUEST:usize = 64 + RECORD;
pub const DOCUMENT:usize = confined_boundary::attestation_parser::MAX_DOCUMENT;
pub const RESPONSE:usize = 35 + DOCUMENT;

fn invalid() -> io::Error { io::ErrorKind::InvalidData.into() }

pub fn identity(executable:[u8;32]) -> DeploymentIdentity {
    let mut identity = super::private_ingress::identity(executable);
    identity.model = Sha256::digest(b"fv-zdr/private-ingress/caller-epoch-completion/v2").into();
    identity
}

pub fn policy(executable:[u8;32],pcrs:[[u8;48];3]) -> io::Result<Policy> {
    let mut policy=super::private_ingress::policy(executable,pcrs)?;
    policy.deployment=identity(executable);
    Ok(policy)
}

pub fn serve(stream:&mut (impl Read+Write), executable:[u8;32], issuer:&mut impl EvidenceProvider,
    resolver:BoxedCryptoResolver, deliver:impl FnOnce(&[u8;RECORD])->io::Result<[u8;32]>,
    attest:impl FnOnce(&[u8;32],&[u8;32],&[u8;32])->io::Result<Vec<u8>>) -> io::Result<()> {
    protocol::serve(stream,identity(executable),issuer,resolver,|request,response| {
        let out=&mut response[..RESPONSE];
        out.fill(0);
        // All application failures use the same encrypted width as success.
        if let Ok(body) = <&[u8;REQUEST]>::try_from(request) {
            let challenge = body[..32].try_into().unwrap();
            let epoch = body[32..64].try_into().unwrap();
            if let Ok(service) = deliver(body[64..].try_into().unwrap()) {
                if let Ok(doc) = attest(challenge,epoch,&service) {
                    if (1..=DOCUMENT).contains(&doc.len()) {
                        out[0]=1;
                        out[1..33].copy_from_slice(&service);
                        out[33..35].copy_from_slice(&(doc.len() as u16).to_be_bytes());
                        out[35..35+doc.len()].copy_from_slice(&doc);
                    }
                }
            }
        }
        Ok(RESPONSE)
    })
}

pub fn verify<'a>(body:&'a [u8],challenge:&[u8;32],epoch:&[u8;32],policy:&Policy,
    verifier:&mut impl EvidenceVerifier) -> io::Result<(&'a [u8;32],&'a [u8])> {
    if body.len()!=RESPONSE || body[0]!=1 { return Err(invalid()); }
    let service=body[1..33].try_into().unwrap();
    let size=u16::from_be_bytes(body[33..35].try_into().unwrap()) as usize;
    if !(1..=DOCUMENT).contains(&size) || body[35+size..].iter().any(|&v|v!=0) {return Err(invalid());}
    let doc=&body[35..35+size];
    let claims=verifier.verify(doc).map_err(|_|invalid())?;
    policy.verify(&claims,&policy.deployment,&recipient::completion_binding_v2(challenge,epoch,service))
        .map_err(|_|invalid())?;
    Ok((service,doc))
}
