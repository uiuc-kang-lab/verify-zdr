// Exercise the compiled public checker against each certificate position.
extern crate date_boundary as boundary;
extern crate date_boundary as confined_boundary;
extern crate vstd;
mod response_io_vectors;
use vstd::prelude::Seq;
use boundary::{attestation_der as der, attestation_document, attestation_parser, attestation_path,
    offer, public_nitro_structure::{certificate_link, chain_names_possible, cose_signature, public_signer, trust_clock_possible as possible}};
use std::io::Read;

// Check the exact public operands at the hash and signature boundary. The
// archived verifier replay independently runs the cryptographic operations.
struct SignatureProbe<'a> {
    signed: &'a [u8],
    key: &'a [u8],
    signature: &'a [u8],
    digest: Option<[u8;48]>,
}
impl attestation_path::Primitives for SignatureProbe<'_> {
    fn sha384(_: Seq<u8>) -> [u8;48] { unreachable!() }
    fn signature_valid(&self, _: Seq<u8>, _: [u8;48], _: Seq<u8>) -> bool { unreachable!() }
    fn hash384(&self, input: &[u8]) -> Option<[u8;48]> {
        assert_eq!(input, self.signed);
        self.digest
    }
    fn verify_signature(&self, key: &[u8], digest: &[u8;48], signature: &[u8]) -> bool {
        assert_eq!(key, self.key);
        assert_eq!(Some(*digest), self.digest);
        signature == self.signature
    }
}
impl boundary::attestation_acceptance::Primitives for SignatureProbe<'_> {
    fn sha256(_: Seq<u8>) -> [u8;32] { unreachable!() }
    fn hash256(&self, _: &[u8]) -> [u8;32] { panic!("unexpected measurement hash") }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let second: u64 = args[1].parse().unwrap();
    let instant = args[2].as_bytes();
    assert_eq!(instant.len(), 13);
    let mut archive = Vec::new();
    std::io::stdin().read_to_end(&mut archive).unwrap();
    let checked_receipt = response_io_vectors::check(&archive);
    assert_eq!(archive[..4], 32u32.to_be_bytes());
    let size = u32::from_be_bytes(archive[36..40].try_into().unwrap()) as usize;
    let evidence = offer::decode(&archive[40..40+size]).unwrap().evidence;
    let env = attestation_parser::decode(evidence).unwrap();
    let doc = attestation_document::parse(env.payload).unwrap();
    let root = include_bytes!("../../tee/nitro/aws-root.der");
    assert_eq!(doc.cabundle[0], root);
    let mut earliest = doc.timestamp.saturating_sub(30000).div_ceil(1000);
    let mut latest = doc.timestamp / 1000 + 300;
    for cert in doc.cabundle.iter().copied().chain(std::iter::once(doc.certificate)) {
        let p = attestation_path::profile(cert).unwrap();
        assert_eq!(attestation_path::dates(cert), Some((p.not_before, p.not_after)));
        earliest = earliest.max(p.not_before);
        latest = latest.min(p.not_after);
    }
    assert!(earliest <= second && second <= latest);
    for t in earliest..=latest { assert!(possible(root, evidence, t, t)); }
    assert!(!possible(root, evidence, 0, earliest-1));
    assert!(!possible(root, evidence, latest+1, u64::MAX));
    assert!(!possible(root, evidence, latest, earliest-1));

    let leaf=attestation_path::profile(doc.certificate).unwrap();
    let point=&doc.certificate[leaf.point.content+1..leaf.point.end];
    assert_eq!(public_signer(evidence), Some(point));
    let signed=attestation_document::signature_structure(env.protected,env.payload).unwrap();
    let mut probe=SignatureProbe { signed:&signed,key:point,signature:env.signature,digest:Some([37;48]) };
    assert_eq!(cose_signature(&probe,evidence),Some(true));
    let mut bad_signature=evidence.to_vec();
    *bad_signature.last_mut().unwrap() ^= 1;
    assert!(boundary::p384_signature::valid_representation(&bad_signature[bad_signature.len()-96..]));
    assert_eq!(cose_signature(&probe,&bad_signature),Some(false));
    probe.digest=None;
    assert_eq!(cose_signature(&probe,evidence),None);

    let chain: Vec<_> = doc.cabundle.iter().copied().chain(std::iter::once(doc.certificate)).collect();
    for (index, edge) in chain.windows(2).enumerate() {
        let (parent, child) = (edge[0], edge[1]);
        let issuer = attestation_path::profile(parent).unwrap();
        let subject = attestation_path::profile(child).unwrap();
        let tbs = subject.certificate.tbs;
        let mut link = SignatureProbe {
            signed: &child[tbs.start..tbs.end],
            key: &parent[issuer.point.content+1..issuer.point.end],
            signature: &subject.signature,
            digest: Some([37;48]),
        };
        assert_eq!(certificate_link(&link, evidence, index), Some(true));
        let offset = child.as_ptr() as usize - evidence.as_ptr() as usize;
        let mut changed = evidence.to_vec();
        changed[offset + subject.certificate.signature.end - 1] ^= 1;
        let altered = attestation_path::profile(&changed[offset..offset+child.len()]).unwrap();
        assert!(boundary::p384_signature::valid_representation(&altered.signature));
        assert_eq!(certificate_link(&link, &changed, index), Some(false));
        link.digest = None;
        assert_eq!(certificate_link(&link, evidence, index), None);
    }
    for absent in [doc.cabundle.len(), usize::MAX] {
        assert_eq!(certificate_link(&probe, evidence, absent), None);
    }

    assert!(chain_names_possible(evidence));
    let mut previous_subject = None;
    let mut split = evidence.to_vec();
    assert!(second < latest && doc.cabundle.len() > 1);
    for (i, cert) in doc.cabundle.iter().copied().chain(std::iter::once(doc.certificate)).enumerate() {
        let offset = cert.as_ptr() as usize - evidence.as_ptr() as usize;
        let fields = der::read_fields(cert, &der::decode(cert).unwrap()).unwrap();
        let profile=attestation_path::profile(cert).unwrap();
        let mut bad_algorithm=evidence.to_vec();
        // Preserve the equality between the two algorithm identifiers.
        bad_algorithm[offset+fields.algorithm.end-1] ^= 1;
        bad_algorithm[offset+profile.certificate.algorithm.end-1] ^= 1;
        let mut bad_serial=evidence.to_vec();
        bad_serial[offset+fields.serial.content] |= 128;
        let mut bad_point=evidence.to_vec();
        bad_point[offset+profile.point.content+2..offset+profile.point.content+50].fill(255);
        for invalid in [&bad_algorithm,&bad_serial,&bad_point] {
            assert!(chain_names_possible(invalid));
            assert_eq!(public_signer(invalid),None);
            assert_eq!(cose_signature(&probe,invalid),Some(false));
        }
        let issuer = offset + fields.issuer.end - 1;
        let subject = offset + fields.subject.end - 1;
        let mut changed = evidence.to_vec();
        changed[issuer] ^= 1;
        assert_eq!(chain_names_possible(&changed), i == 0);
        if let Some(parent) = previous_subject {
            changed[parent] ^= 1;
            assert!(chain_names_possible(&changed));
        }
        let mut changed = evidence.to_vec();
        changed[subject] ^= 1;
        assert_eq!(chain_names_possible(&changed), i == doc.cabundle.len());
        previous_subject = Some(subject);
        let start = der::read(cert, fields.validity.content, 23).unwrap();
        let end = der::read(cert, start.end, 23).unwrap();
        assert_eq!(end.end, fields.validity.end);
        // Individually the original chain allows both adjacent seconds. Fix
        // an intermediate to the first second and the leaf to the second.
        if i == 1 || i == doc.cabundle.len() {
            let when = if i == 1 { instant } else { args[3].as_bytes() };
            for time in [start, end] {
                split[offset+time.content..offset+time.end].copy_from_slice(when);
            }
        }
        for (date, intersects) in [(instant, true), (b"350101000000Z".as_slice(), false)] {
            let mut changed = evidence.to_vec();
            for time in [start, end] {
                changed[offset+time.content..offset+time.end].copy_from_slice(date);
            }
            // Keep root equality true when isolating the root date check.
            let anchor = if i == 0 { &changed[offset..offset+cert.len()] } else { root.as_slice() };
            assert_eq!(possible(anchor, &changed, 0, u64::MAX), intersects);
            if intersects {
                assert!(possible(anchor, &changed, second, second));
                assert!(!possible(anchor, &changed, 0, second-1));
                assert!(!possible(anchor, &changed, second+1, u64::MAX));
            }
        }
    }
    assert!(!possible(root, &split, 0, u64::MAX));
    println!("{} {} {}", latest-earliest+1, doc.cabundle.len()+1, u8::from(checked_receipt));
}
