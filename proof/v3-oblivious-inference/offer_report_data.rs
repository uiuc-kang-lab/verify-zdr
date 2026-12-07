extern crate confined_boundary as boundary;
extern crate vstd;
use vstd::prelude::Seq;
use std::io::{Read, Write};
// Early rejection must return before any cryptographic primitive is called.
struct NoCrypto;
impl boundary::attestation_path::Primitives for NoCrypto {
    fn sha384(_: Seq<u8>) -> [u8; 48] { unreachable!() }
    fn signature_valid(&self, _: Seq<u8>, _: [u8; 48], _: Seq<u8>) -> bool { unreachable!() }
    fn hash384(&self, _: &[u8]) -> Option<[u8; 48]> { panic!("unexpected SHA-384") }
    fn verify_signature(&self, _: &[u8], _: &[u8; 48], _: &[u8]) -> bool { panic!("unexpected ECDSA") }
}
impl boundary::attestation_acceptance::Primitives for NoCrypto {
    fn sha256(_: Seq<u8>) -> [u8; 32] { unreachable!() }
    fn hash256(&self, _: &[u8]) -> [u8; 32] { panic!("unexpected measurement digest") }
}

fn main() {
    let mut body = Vec::new();
    std::io::stdin().read_to_end(&mut body).unwrap();
    let offer = boundary::offer::decode(&body).unwrap();
    if std::env::args().nth(1).as_deref() == Some("--configuration") {
        assert!(boundary::offer::valid_limits(offer.max_request, offer.max_response));
        let input = boundary::preimage::configuration(offer.max_request, offer.max_response);
        std::io::stdout().write_all(&input).unwrap();
        return;
    }
    let env = boundary::attestation_parser::decode(offer.evidence).unwrap();
    if std::env::args().nth(1).as_deref() == Some("--payload-offset") {
        println!("{}", env.payload.as_ptr() as usize - body.as_ptr() as usize);
        return;
    }
    let doc = boundary::attestation_document::parse(env.payload).unwrap();
    if std::env::args().nth(1).as_deref() == Some("--early-rejection") {
        let second = std::env::args().nth(2).unwrap().parse::<u64>().unwrap();
        let root = include_bytes!("../../tee/nitro/aws-root.der");
        let error = boundary::attestation_acceptance::verify(&NoCrypto, root, offer.evidence, second).err().unwrap();
        println!("{:?}", error);
        return;
    }
    if std::env::args().nth(1).as_deref() == Some("--child-issuer-offsets") {
        for cert in doc.cabundle.iter().skip(1).copied().chain(std::iter::once(doc.certificate)) {
            let decoded = boundary::attestation_der::decode(cert).unwrap();
            let fields = boundary::attestation_der::read_fields(cert, &decoded).unwrap();
            println!("{}", cert.as_ptr() as usize - body.as_ptr() as usize + fields.issuer.end - 1);
        }
        return;
    }
    let mut output = std::io::stdout().lock();
    if std::env::args().nth(1).as_deref() == Some("--certificate-chain") {
        for cert in doc.cabundle.iter().copied().chain(std::iter::once(doc.certificate)) {
            writeln!(output, "{}", cert.iter().map(|b| format!("{b:02x}")).collect::<String>()).unwrap();
        }
        return;
    }
    if std::env::args().nth(1).as_deref() == Some("--measurement") {
        let preimage = boundary::attestation_acceptance::measurement_preimage(&doc.pcrs);
        output.write_all(&preimage).unwrap();
        return;
    }
    output.write_all(&doc.report_data).unwrap();
    if std::env::args().nth(1).as_deref() == Some("--clock") {
        output.write_all(&doc.timestamp.to_be_bytes()).unwrap();
        for der in doc.cabundle.iter().copied().chain(std::iter::once(doc.certificate)) {
            let profile = boundary::attestation_path::profile(der).unwrap();
            output.write_all(&profile.not_before.to_be_bytes()).unwrap();
            output.write_all(&profile.not_after.to_be_bytes()).unwrap();
        }
    }
}
