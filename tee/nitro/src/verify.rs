//! Strict Nitro COSE/PKI verification. Trust anchor is compiled in, never supplied by the peer.
use confined_boundary::{attestation_acceptance as checked, attestation_parser,attestation_path};
#[cfg(test)]
use crate::config::{measurement, PLATFORM};
use confined_tee::{
    channel::{Error, EvidenceVerifier, MAX_EVIDENCE_BYTES},
    policy::{SecurityProfile, TcbStatus, VerifiedEvidence},
};
use openssl::{
    bn::BigNum,
    ecdsa::EcdsaSig,
    hash::MessageDigest,
    nid::Nid,
    ec::{EcGroup,EcKey,EcPoint},
    bn::BigNumContext,

};
#[cfg(test)]
use openssl::x509::{X509KeyUsage,X509};
#[cfg(test)]
use serde_bytes::ByteBuf;
#[cfg(test)]
use serde_cbor::Value;
#[cfg(test)]
use std::collections::BTreeMap;
use std::time::{SystemTime, UNIX_EPOCH};

const _: () = assert!(MAX_EVIDENCE_BYTES == attestation_parser::MAX_DOCUMENT);

pub struct NitroVerifier;
impl EvidenceVerifier for NitroVerifier {
    fn verify(&mut self, evidence: &[u8]) -> Result<VerifiedEvidence, Error> {
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|_| Error::Evidence)?
            .as_secs();
        verify_with_root_der(evidence, now, include_bytes!("../aws-root.der"))
    }
}
// These are individual cryptographic primitives. The checked path validator
// supplies the exact public point, SHA-384 input and canonical 96-byte r||s.
pub(crate) struct NativeVerifier;
impl confined_boundary::nitro_client::Authority for NativeVerifier {
    fn root(&self) -> &[u8] { include_bytes!("../aws-root.der") }
    fn now(&self) -> Option<u64> {
        Some(SystemTime::now().duration_since(UNIX_EPOCH).ok()?.as_secs())
    }
}
impl attestation_path::Primitives for NativeVerifier {
    fn hash384(&self, bytes: &[u8]) -> Option<[u8; 48]> {
        openssl::hash::hash(MessageDigest::sha384(), bytes).ok()?.as_ref().try_into().ok()
    }
    fn verify_signature(&self, point: &[u8], digest: &[u8; 48], signature: &[u8]) -> bool {
        let Some((r,s))=confined_boundary::p384_signature::components(signature) else {return false;};
        let check = || -> Result<bool, Box<dyn std::error::Error>> {
            let group=EcGroup::from_curve_name(Nid::SECP384R1)?;
            let mut context=BigNumContext::new()?;
            let point=EcPoint::from_bytes(&group,point,&mut context)?;
            if point.is_infinity(&group) || !point.is_on_curve(&group,&mut context)? {return Ok(false);}
            let key=EcKey::from_public_key(&group,&point)?;
            key.check_key()?;
            let sig = EcdsaSig::from_private_components(
                BigNum::from_slice(r)?,
                BigNum::from_slice(s)?,
            )?;
            Ok(sig.verify(digest, &key)?)
        };
        check().unwrap_or(false)
    }
}
impl checked::Primitives for NativeVerifier {
    fn hash256(&self, bytes: &[u8]) -> [u8; 32] {
        use sha2::{Digest, Sha256};
        Sha256::digest(bytes).into()
    }
}
// Private root injection exists only to exercise the real verifier with locally signed fixtures.
#[cfg(test)]
fn verify_with_root(evidence: &[u8], now: u64, root: &X509) -> Result<VerifiedEvidence, Error> {
    verify_with_root_der(evidence,now,&root.to_der().map_err(|_| Error::Evidence)?)
}
fn verify_with_root_der(evidence: &[u8], now: u64, root: &[u8]) -> Result<VerifiedEvidence, Error> {
    let accepted = checked::verify(&NativeVerifier, root, evidence, now).map_err(|_| Error::Evidence)?;
    let view = accepted.evidence();
    let tcb_status = match view.tcb {
        confined_boundary::policy::Tcb::UpToDate => TcbStatus::UpToDate,
        confined_boundary::policy::Tcb::AwsManaged => TcbStatus::AwsManaged,
        confined_boundary::policy::Tcb::OutOfDate => TcbStatus::OutOfDate,
        confined_boundary::policy::Tcb::Revoked => TcbStatus::Revoked,
        confined_boundary::policy::Tcb::Unknown => TcbStatus::Unknown,
    };
    Ok(VerifiedEvidence {
        profile: SecurityProfile {
            platform: std::str::from_utf8(view.platform).map_err(|_| Error::Evidence)?.into(),
            measurement: view.measurement.to_vec(),
            debug: view.debug,
            application_enclave: view.application_enclave,
            tcb_status,
        },
        report_data: *view.binding,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use openssl::{
        asn1::Asn1Time,
        pkey::{PKey, Private},
        x509::{
            extension::{AuthorityKeyIdentifier, BasicConstraints, KeyUsage, SubjectKeyIdentifier},
            X509NameBuilder,
        },
    };
    fn certificate(
        key: &PKey<Private>,
        issuer: Option<(&X509, &PKey<Private>)>,
        ca: bool,
        now: u64,
    ) -> X509 {
        certificate_with_usage(
            key,
            issuer,
            ca,
            now,
            Some(if ca {
                X509KeyUsage::KEY_CERT_SIGN
            } else {
                X509KeyUsage::DIGITAL_SIGNATURE
            }),
            MessageDigest::sha384(),
        )
    }
    fn certificate_with_usage(
        key: &PKey<Private>,
        issuer: Option<(&X509, &PKey<Private>)>,
        ca: bool,
        now: u64,
        usage: Option<X509KeyUsage>,
        digest: MessageDigest,
    ) -> X509 {
        let mut name = X509NameBuilder::new().unwrap();
        name.append_entry_by_text("CN", if ca { "fixture root" } else { "fixture leaf" })
            .unwrap();
        let name = name.build();
        let mut b = X509::builder().unwrap();
        b.set_version(2).unwrap();
        b.set_serial_number(
            &BigNum::from_u32(if ca { 1 } else { 2 })
                .unwrap()
                .to_asn1_integer()
                .unwrap(),
        )
        .unwrap();
        b.set_subject_name(&name).unwrap();
        b.set_issuer_name(issuer.map(|x| x.0.subject_name()).unwrap_or(&name))
            .unwrap();
        b.set_pubkey(key).unwrap();
        b.set_not_before(&Asn1Time::from_unix((now - 3600) as i64).unwrap())
            .unwrap();
        b.set_not_after(&Asn1Time::from_unix((now + 3600) as i64).unwrap())
            .unwrap();
        let mut bc = BasicConstraints::new();
        bc.critical();
        if ca {
            bc.ca();
        }
        b.append_extension(bc.build().unwrap()).unwrap();
        if let Some(usage) = usage {
            let mut ku = KeyUsage::new();
            ku.critical();
            if usage.contains(X509KeyUsage::KEY_CERT_SIGN) {
                ku.key_cert_sign();
            }
            if usage.contains(X509KeyUsage::DIGITAL_SIGNATURE) {
                ku.digital_signature();
            }
            if usage.contains(X509KeyUsage::KEY_ENCIPHERMENT) {
                ku.key_encipherment();
            }
            if usage.contains(X509KeyUsage::CRL_SIGN) {
                ku.crl_sign();
            }
            b.append_extension(ku.build().unwrap()).unwrap();
        }
        let ski = SubjectKeyIdentifier::new()
            .build(&b.x509v3_context(issuer.map(|x| x.0.as_ref()), None))
            .unwrap();
        b.append_extension(ski).unwrap();
        if issuer.is_some() {
            let aki = AuthorityKeyIdentifier::new()
                .keyid(true)
                .build(&b.x509v3_context(issuer.map(|x| x.0.as_ref()), None))
                .unwrap();
            b.append_extension(aki).unwrap();
        }
        b.sign(issuer.map(|x| x.1).unwrap_or(key), digest).unwrap();
        b.build()
    }
    struct Fixture {
        root: X509,
        root_key: PKey<Private>,
        leaf: X509,
        key: PKey<Private>,
        now: u64,
    }
    impl Fixture {
        fn new() -> Self {
            let now = 1_790_000_000;
            let group = EcGroup::from_curve_name(Nid::SECP384R1).unwrap();
            let root_key = PKey::from_ec_key(EcKey::generate(&group).unwrap()).unwrap();
            let root = certificate(&root_key, None, true, now);
            let key = PKey::from_ec_key(EcKey::generate(&group).unwrap()).unwrap();
            let leaf = certificate(&key, Some((&root, &root_key)), false, now);
            Self {
                root,
                root_key,
                leaf,
                key,
                now,
            }
        }
        fn document(&self) -> Value {
            let bytes = |b: Vec<u8>| Value::Bytes(b);
            Value::Map(BTreeMap::from([
                (
                    Value::Text("module_id".into()),
                    Value::Text("fixture".into()),
                ),
                (
                    Value::Text("timestamp".into()),
                    Value::Integer((self.now * 1000).into()),
                ),
                (Value::Text("digest".into()), Value::Text("SHA384".into())),
                (
                    Value::Text("pcrs".into()),
                    Value::Map(
                        (0..3)
                            .map(|i| (Value::Integer(i), bytes(vec![i as u8 + 1; 48])))
                            .collect(),
                    ),
                ),
                (
                    Value::Text("certificate".into()),
                    bytes(self.leaf.to_der().unwrap()),
                ),
                (
                    Value::Text("cabundle".into()),
                    Value::Array(vec![bytes(self.root.to_der().unwrap())]),
                ),
                (Value::Text("user_data".into()), bytes(vec![7; 32])),
                (Value::Text("nonce".into()), Value::Null),
                (Value::Text("public_key".into()), Value::Null),
            ]))
        }
        fn sign(&self, doc: Value) -> Vec<u8> {
            let payload = serde_cbor::to_vec(&doc).unwrap();
            self.sign_payload(payload)
        }
        fn sign_payload(&self, payload: Vec<u8>) -> Vec<u8> {
            let protected = vec![0xa1, 1, 0x38, 0x22];
            let signed = serde_cbor::to_vec(&(
                "Signature1",
                ByteBuf::from(protected.clone()),
                ByteBuf::new(),
                ByteBuf::from(payload.clone()),
            ))
            .unwrap();
            let digest = openssl::hash::hash(MessageDigest::sha384(), &signed).unwrap();
            let sig = EcdsaSig::sign(&digest, &self.key.ec_key().unwrap()).unwrap();
            let mut raw = sig.r().to_vec_padded(48).unwrap();
            raw.extend(sig.s().to_vec_padded(48).unwrap());
            serde_cbor::to_vec(&(
                ByteBuf::from(protected),
                BTreeMap::<i32, i32>::new(),
                ByteBuf::from(payload),
                ByteBuf::from(raw),
            ))
            .unwrap()
        }
    }
    #[test]
    fn signed_fixture_passes_but_not_aws_root() {
        let f = Fixture::new();
        let b = f.sign(f.document());
        let v = verify_with_root(&b, f.now, &f.root).unwrap();
        assert_eq!(v.report_data, [7; 32]);
        assert_eq!(v.profile.tcb_status, TcbStatus::AwsManaged);
        assert_eq!(v.profile.platform, PLATFORM);
        assert_eq!(v.profile.measurement, measurement(&[[1;48],[2;48],[3;48]]));
        assert!(!v.profile.debug);
        assert!(!v.profile.application_enclave);
        let root=f.root.to_der().unwrap();
        let claims=confined_boundary::nitro_client::verify_claims_at(&NativeVerifier,&root,&b,f.now).unwrap();
        assert_eq!(claims.platform,PLATFORM.as_bytes());
        assert_eq!(claims.measurement,v.profile.measurement);
        assert_eq!(claims.binding,v.report_data);
        assert!(!claims.debug && !claims.application_enclave);
        assert_eq!(claims.tcb,confined_boundary::policy::Tcb::AwsManaged);
        assert!(confined_boundary::nitro_client::verify_claims_at(&NativeVerifier,&root,&b,f.now+4000).is_none());
        assert!(confined_boundary::nitro_client::verify_claims(&NativeVerifier,&b).is_none());
        assert!(NitroVerifier.verify(&b).is_err());
        assert!(verify_with_root(&b, f.now + 4000, &f.root).is_err());
    }
    #[test]
    fn rejects_signed_bad_claims() {
        let f = Fixture::new();
        for (field, value) in [
            ("timestamp", Value::Integer(((f.now - 301) * 1000).into())),
            ("timestamp", Value::Integer(((f.now + 31) * 1000).into())),
            ("digest", Value::Text("SHA256".into())),
            ("user_data", Value::Bytes(vec![0; 31])),
            (
                "pcrs",
                Value::Map(
                    (0..3)
                        .map(|i| (Value::Integer(i), Value::Bytes(vec![0; 48])))
                        .collect(),
                ),
            ),
            ("pcrs", Value::Map(BTreeMap::new())),
            ("nonce", Value::Bytes(vec![1; 32])),
        ] {
            let Value::Map(mut d) = f.document() else {
                unreachable!()
            };
            d.insert(Value::Text(field.into()), value);
            assert!(
                verify_with_root(&f.sign(Value::Map(d)), f.now, &f.root).is_err(),
                "{field}"
            );
        }
    }
    #[test]
    fn rejects_tamper_wrong_root_and_truncation() {
        let f = Fixture::new();
        let b = f.sign(f.document());
        let other = Fixture::new();
        assert!(verify_with_root(&b, f.now, &other.root).is_err());
        for len in [0, 1, 10, b.len() - 1] {
            assert!(verify_with_root(&b[..len], f.now, &f.root).is_err());
        }
        let mut b = b;
        let n = b.len();
        b[n - 1] ^= 1;
        assert!(verify_with_root(&b, f.now, &f.root).is_err());
    }
    #[test]
    fn certificate_expiry_is_checked_separately_from_document_freshness() {
        let f = Fixture::new();
        let Value::Map(mut d) = f.document() else {
            unreachable!()
        };
        d.insert(
            Value::Text("timestamp".into()),
            Value::Integer(((f.now + 4000) * 1000).into()),
        );
        assert!(verify_with_root(&f.sign(Value::Map(d)), f.now + 4000, &f.root).is_err());
    }
    #[test]
    fn certificate_fields_must_have_no_trailing_bytes() {
        let f = Fixture::new();
        for field in ["certificate", "cabundle"] {
            let Value::Map(mut d) = f.document() else {
                unreachable!()
            };
            let mut der = if field == "certificate" {
                f.leaf.to_der().unwrap()
            } else {
                f.root.to_der().unwrap()
            };
            der.extend_from_slice(&[0, 1, 2]);
            // Establish the dependency behavior this guard compensates for.
            assert!(X509::from_der(&der).is_ok());
            let cert = Value::Bytes(der);
            d.insert(
                Value::Text(field.into()),
                if field == "certificate" {
                    cert
                } else {
                    Value::Array(vec![cert])
                },
            );
            assert!(verify_with_root(&f.sign(Value::Map(d)), f.now, &f.root).is_err());
        }
    }
    #[test]
    fn rejects_missing_or_inappropriate_leaf_key_usage() {
        let mut f = Fixture::new();
        for usage in [
            None,
            Some(X509KeyUsage::KEY_ENCIPHERMENT),
            Some(X509KeyUsage::DIGITAL_SIGNATURE | X509KeyUsage::KEY_CERT_SIGN),
            Some(X509KeyUsage::DIGITAL_SIGNATURE | X509KeyUsage::CRL_SIGN),
        ] {
            f.leaf = certificate_with_usage(
                &f.key,
                Some((&f.root, &f.root_key)),
                false,
                f.now,
                usage,
                MessageDigest::sha384(),
            );
            assert!(verify_with_root(&f.sign(f.document()), f.now, &f.root).is_err());
        }
    }
    #[test]
    fn rejects_signed_leaf_on_wrong_ec_curve() {
        let mut f=Fixture::new();
        let group=EcGroup::from_curve_name(Nid::X9_62_PRIME256V1).unwrap();
        f.key=PKey::from_ec_key(EcKey::generate(&group).unwrap()).unwrap();
        f.leaf=certificate(&f.key,Some((&f.root,&f.root_key)),false,f.now);
        assert!(!confined_boundary::attestation_der::signing_leaf(&f.leaf.to_der().unwrap()));
        assert!(verify_with_root(&f.sign(f.document()),f.now,&f.root).is_err());
    }
    #[test]
    fn checked_leaf_usage_agrees_with_signed_openssl_extensions() {
        let f=Fixture::new();
        for usage in [X509KeyUsage::DIGITAL_SIGNATURE,
            X509KeyUsage::DIGITAL_SIGNATURE | X509KeyUsage::KEY_ENCIPHERMENT,
            X509KeyUsage::KEY_ENCIPHERMENT,
            X509KeyUsage::DIGITAL_SIGNATURE | X509KeyUsage::KEY_CERT_SIGN,
            X509KeyUsage::DIGITAL_SIGNATURE | X509KeyUsage::CRL_SIGN] {
            let leaf=certificate_with_usage(&f.key,Some((&f.root,&f.root_key)),false,f.now,
                Some(usage),MessageDigest::sha384());
            let native=leaf.key_usage().unwrap();
            let expected=native.contains(X509KeyUsage::DIGITAL_SIGNATURE)
                && !native.intersects(X509KeyUsage::KEY_CERT_SIGN|X509KeyUsage::CRL_SIGN);
            assert_eq!(confined_boundary::attestation_der::signing_leaf(&leaf.to_der().unwrap()),expected);
        }
    }
    #[test]
    fn rejects_weak_certificate_signature_even_with_valid_cose_signature() {
        let mut f = Fixture::new();
        f.leaf = certificate_with_usage(
            &f.key,
            Some((&f.root, &f.root_key)),
            false,
            f.now,
            Some(X509KeyUsage::DIGITAL_SIGNATURE),
            MessageDigest::sha1(),
        );
        assert!(verify_with_root(&f.sign(f.document()), f.now, &f.root).is_err());
    }
    #[test]
    fn document_byte_fields_reject_integer_arrays_and_text_rejects_bytes() {
        let f = Fixture::new();
        for field in ["certificate", "user_data"] {
            let Value::Map(mut d) = f.document() else {
                unreachable!()
            };
            let value = d.get_mut(&Value::Text(field.into())).unwrap();
            let Value::Bytes(b) = value else {
                unreachable!()
            };
            *value = Value::Array(b.iter().map(|b| Value::Integer((*b).into())).collect());
            assert!(verify_with_root(&f.sign(Value::Map(d)), f.now, &f.root).is_err());
        }
        for field in ["module_id", "digest"] {
            let Value::Map(mut d) = f.document() else {
                unreachable!()
            };
            let value = d.get_mut(&Value::Text(field.into())).unwrap();
            let Value::Text(s) = value else {
                unreachable!()
            };
            *value = Value::Bytes(s.as_bytes().to_vec());
            assert!(verify_with_root(&f.sign(Value::Map(d)), f.now, &f.root).is_err());
        }
    }
    #[test]
    fn rejects_signed_duplicate_document_fields_including_null_optionals() {
        let f = Fixture::new();
        let Value::Map(d) = f.document() else {
            unreachable!()
        };
        for name in ["timestamp", "pcrs", "user_data", "nonce", "public_key"] {
            let mut payload = serde_cbor::to_vec(&Value::Map(d.clone())).unwrap();
            assert_eq!(payload[0], 0xa9);
            payload[0] += 1;
            let key = Value::Text(name.into());
            payload.extend(serde_cbor::to_vec(&key).unwrap());
            payload.extend(serde_cbor::to_vec(d.get(&key).unwrap()).unwrap());
            assert!(
                verify_with_root(&f.sign_payload(payload), f.now, &f.root).is_err(),
                "duplicate {name}"
            );
        }
    }
    #[test]
    fn rejects_signed_duplicate_pcr_indices() {
        let f = Fixture::new();
        let Value::Map(d) = f.document() else {
            unreachable!()
        };
        let mut payload = vec![0xa9];
        for (k, v) in d {
            payload.extend(serde_cbor::to_vec(&k).unwrap());
            let mut value = serde_cbor::to_vec(&v).unwrap();
            if k == Value::Text("pcrs".into()) {
                assert_eq!(value[0], 0xa3);
                value[0] += 1;
                value.extend(serde_cbor::to_vec(&Value::Integer(0)).unwrap());
                value.extend(serde_cbor::to_vec(&Value::Bytes(vec![1; 48])).unwrap());
            }
            payload.extend(value);
        }
        assert!(verify_with_root(&f.sign_payload(payload), f.now, &f.root).is_err());
    }
    #[test]
    fn rejects_oversized_containers_and_trailing_cbor() {
        let f = Fixture::new();
        let Value::Map(mut d) = f.document() else {
            unreachable!()
        };
        d.insert(
            Value::Text("cabundle".into()),
            Value::Array(vec![Value::Bytes(f.root.to_der().unwrap()); 17]),
        );
        assert!(verify_with_root(&f.sign(Value::Map(d)), f.now, &f.root).is_err());
        let mut evidence = f.sign(f.document());
        evidence.push(0);
        assert!(verify_with_root(&evidence, f.now, &f.root).is_err());
        let mut payload = serde_cbor::to_vec(&f.document()).unwrap();
        payload.push(0);
        assert!(verify_with_root(&f.sign_payload(payload), f.now, &f.root).is_err());
        assert!(verify_with_root(&vec![0; MAX_EVIDENCE_BYTES + 1], f.now, &f.root).is_err());
    }
    #[test]
    fn freshness_boundaries_and_time_overflow_fail_closed() {
        let f = Fixture::new();
        for (offset, accepted) in [
            (-300_001i64, false),
            (-300_000, true),
            (30_000, true),
            (30_001, false),
        ] {
            let Value::Map(mut d) = f.document() else {
                unreachable!()
            };
            d.insert(
                Value::Text("timestamp".into()),
                Value::Integer((f.now as i128 * 1000) + i128::from(offset)),
            );
            assert_eq!(
                verify_with_root(&f.sign(Value::Map(d)), f.now, &f.root).is_ok(),
                accepted
            );
        }
        assert!(verify_with_root(&f.sign(f.document()), u64::MAX, &f.root).is_err());
    }
    #[test]
    fn rejects_unprotected_algorithm_and_wrong_cose_tag() {
        let f = Fixture::new();
        let b = f.sign(f.document());
        let Value::Array(mut parts) = serde_cbor::from_slice::<Value>(&b).unwrap() else {
            unreachable!()
        };
        parts[1] = Value::Map(BTreeMap::from([(Value::Integer(1), Value::Integer(-35))]));
        let bad = serde_cbor::to_vec(&Value::Array(parts)).unwrap();
        assert!(verify_with_root(&bad, f.now, &f.root).is_err());
        let original: Value = serde_cbor::from_slice(&b).unwrap();
        let tagged = serde_cbor::to_vec(&Value::Tag(18, Box::new(original.clone()))).unwrap();
        assert!(verify_with_root(&tagged, f.now, &f.root).is_ok());
        let bad_tag = serde_cbor::to_vec(&Value::Tag(17, Box::new(original))).unwrap();
        assert!(verify_with_root(&bad_tag, f.now, &f.root).is_err());
    }
    #[test]
    fn signed_fixture_supports_definite_nonminimal_widths_and_rejects_indefinite_envelope() {
        let f = Fixture::new();
        let original = f.sign(f.document());
        let fields = attestation_parser::decode(&original).unwrap();
        let mut wide = Vec::new();
        let mut head = |major: u8, argument: usize| {
            wide.push(major * 32 + 27);
            wide.extend_from_slice(&(argument as u64).to_be_bytes());
        };
        head(6, 18);
        head(4, 4);
        head(2, fields.protected.len());
        wide.extend_from_slice(fields.protected);
        wide.push(0xa0);
        wide.push(0x5b);
        wide.extend_from_slice(&(fields.payload.len() as u64).to_be_bytes());
        wide.extend_from_slice(fields.payload);
        wide.extend_from_slice(&[0x58, 96]);
        wide.extend_from_slice(fields.signature);
        assert!(verify_with_root(&wide, f.now, &f.root).is_ok());

        let mut indefinite_array = vec![0x9f];
        indefinite_array.extend_from_slice(&original[1..]);
        indefinite_array.push(0xff);
        // COSE envelope framing requires a definite array.
        assert!(serde_cbor::from_slice::<Value>(&indefinite_array).is_ok());
        assert!(verify_with_root(&indefinite_array, f.now, &f.root).is_err());
    }
    #[test]
    fn nitro_break_terminated_map_authenticates_its_original_wire_bytes() {
        let f = Fixture::new();
        let mut payload = serde_cbor::to_vec(&f.document()).unwrap();
        assert_eq!(payload[0], 0xa9);
        payload[0] = 0xbf;
        payload.push(0xff);
        let signed = f.sign_payload(payload.clone());
        assert!(verify_with_root(&signed, f.now, &f.root).is_ok());

        let fields = attestation_parser::decode(&signed).unwrap();
        payload[0] = 0xa9;
        payload.pop();
        let reframed = serde_cbor::to_vec(&(
            ByteBuf::from(fields.protected.to_vec()), BTreeMap::<i32, i32>::new(),
            ByteBuf::from(payload), ByteBuf::from(fields.signature.to_vec()),
        )).unwrap();
        assert!(verify_with_root(&reframed, f.now, &f.root).is_err());
    }
    #[test]
    fn aws_root_is_pinned() {
        let root = X509::from_pem(include_bytes!("../aws-root.pem")).unwrap();
        assert_eq!(root.to_der().unwrap(),include_bytes!("../aws-root.der"));
        assert_eq!(
            root.digest(MessageDigest::sha256()).unwrap().as_ref(),
            crate::config::hex::<32>(
                "641a0321a3e244efe456463195d606317ed7cdcc3c1756e09893f3c68f79bb5b"
            )
            .unwrap()
        );
    }
    fn path_result(root:&[u8],leaf:&[u8],chain:&[Vec<u8>],now:u64)->Result<(),attestation_path::Rejection> {
        attestation_path::verify(&NativeVerifier,root,leaf,&chain.iter().map(Vec::as_slice).collect(),now).map(|_|())
    }
    fn raw_extension(oid:&str,critical:bool,value:&[u8])->openssl::x509::X509Extension {
        openssl::x509::X509Extension::new_from_der(
            &openssl::asn1::Asn1Object::from_str(oid).unwrap(),critical,
            &openssl::asn1::Asn1OctetString::new_from_bytes(value).unwrap()).unwrap()
    }
    fn signed_with_extensions(key:&PKey<Private>,issuer:Option<(&X509,&PKey<Private>)>,now:u64,
        name:&str,extensions:Vec<openssl::x509::X509Extension>)->X509 {
        let mut subject=X509NameBuilder::new().unwrap();subject.append_entry_by_text("CN",name).unwrap();let subject=subject.build();
        let mut b=X509::builder().unwrap();b.set_version(2).unwrap();
        b.set_serial_number(&BigNum::from_u32(3).unwrap().to_asn1_integer().unwrap()).unwrap();
        b.set_subject_name(&subject).unwrap();b.set_issuer_name(issuer.map(|x|x.0.subject_name()).unwrap_or(&subject)).unwrap();
        b.set_pubkey(key).unwrap();b.set_not_before(&Asn1Time::from_unix((now-3600) as i64).unwrap()).unwrap();
        b.set_not_after(&Asn1Time::from_unix((now+3600) as i64).unwrap()).unwrap();
        for e in extensions {b.append_extension(e).unwrap();}
        b.sign(issuer.map(|x|x.1).unwrap_or(key),MessageDigest::sha384()).unwrap();b.build()
    }
    fn leaf_extensions()->Vec<openssl::x509::X509Extension> {
        vec![raw_extension("2.5.29.19",true,&[48,0]),raw_extension("2.5.29.15",true,&[3,2,7,128])]
    }
    #[test]
    fn signed_extension_policy_rejects_duplicates_unknown_constraints_and_critical_identifiers() {
        use attestation_path::Rejection;
        let f=Fixture::new();let root=f.root.to_der().unwrap();
        for (oid,critical,value) in [
            ("2.5.29.19",true,vec![48,0]), // Duplicate basicConstraints.
            ("2.5.29.15",false,vec![3,2,7,128]), // Duplicate keyUsage, regardless of criticality.
            ("2.5.29.30",false,vec![48,0]), // Noncritical nameConstraints is still unsupported.
            ("2.5.29.30",true,vec![48,0]),
            ("2.5.29.37",false,vec![48,0]), // Extended key usage is not silently ignored.
            ("1.2.3.4",false,vec![5,0]),
            ("2.5.29.14",true,[vec![4,20],vec![1;20]].concat()),
            ("2.5.29.35",true,[vec![48,22,128,20],vec![1;20]].concat()),
            ("2.5.29.31",true,vec![48,0]),
        ] {
            let mut ex=leaf_extensions();ex.push(raw_extension(oid,critical,&value));
            let cert=signed_with_extensions(&f.key,Some((&f.root,&f.root_key)),f.now,"fixture leaf",ex);
            assert!(cert.verify(&f.root_key).unwrap()); // Rejection is policy, not a broken signature.
            assert_eq!(path_result(&root,&cert.to_der().unwrap(),&[root.clone()],f.now),Err(Rejection::Profile),"{oid}, critical {critical}");
        }
        for extensions in [
            vec![raw_extension("2.5.29.15",true,&[3,2,7,128])],
            vec![raw_extension("2.5.29.19",false,&[48,0]),raw_extension("2.5.29.15",true,&[3,2,7,128])],
            vec![raw_extension("2.5.29.19",true,&[48,0])],
        ] {
            let cert=signed_with_extensions(&f.key,Some((&f.root,&f.root_key)),f.now,"fixture leaf",extensions);
            assert_eq!(path_result(&root,&cert.to_der().unwrap(),&[root.clone()],f.now),Err(Rejection::Profile));
        }
        // Optional identifiers may both be absent. If AKI is supplied it must match parent SKI.
        let cert=signed_with_extensions(&f.key,Some((&f.root,&f.root_key)),f.now,"fixture leaf",leaf_extensions());
        assert_eq!(path_result(&root,&cert.to_der().unwrap(),&[root.clone()],f.now),Ok(()));
        let mut ex=leaf_extensions();ex.push(raw_extension("2.5.29.35",false,&[vec![48,22,128,20],vec![1;20]].concat()));
        let cert=signed_with_extensions(&f.key,Some((&f.root,&f.root_key)),f.now,"fixture leaf",ex);
        assert_eq!(path_result(&root,&cert.to_der().unwrap(),&[root.clone()],f.now),Err(Rejection::Link));
    }
    #[test]
    fn signed_chain_enforces_ca_usage_path_length_leaf_role_and_inclusive_time() {
        use attestation_path::Rejection;
        let f=Fixture::new();
        let root_ext=|pathlen:bool|vec![raw_extension("2.5.29.19",true,if pathlen {&[48,6,1,1,255,2,1,0]} else {&[48,3,1,1,255]}),raw_extension("2.5.29.15",true,&[3,2,2,4])];
        let root=signed_with_extensions(&f.root_key,None,f.now,"fixture root",root_ext(true));
        let intermediate=signed_with_extensions(&f.key,Some((&root,&f.root_key)),f.now,"intermediate",root_ext(false));
        let leaf=signed_with_extensions(&f.key,Some((&intermediate,&f.key)),f.now,"leaf",leaf_extensions());
        let rd=root.to_der().unwrap();let id=intermediate.to_der().unwrap();let ld=leaf.to_der().unwrap();
        assert_eq!(path_result(&rd,&ld,&[rd.clone(),id.clone()],f.now),Err(Rejection::PathLength));
        let root=signed_with_extensions(&f.root_key,None,f.now,"fixture root",root_ext(false));let rd=root.to_der().unwrap();
        // Same root key/name permits the existing intermediate signature; exact root bytes are repinned here only in this fixture.
        assert_eq!(path_result(&rd,&ld,&[rd.clone(),id.clone()],f.now),Ok(()));
        for now in [f.now-3600,f.now+3600] {assert_eq!(path_result(&rd,&ld,&[rd.clone(),id.clone()],now),Ok(()));}
        for now in [f.now-3601,f.now+3601] {assert_eq!(path_result(&rd,&ld,&[rd.clone(),id.clone()],now),Err(Rejection::Time));}
        for extensions in [leaf_extensions(),vec![raw_extension("2.5.29.19",true,&[48,3,1,1,255]),raw_extension("2.5.29.15",true,&[3,2,7,128])]] {
            let ca=signed_with_extensions(&f.key,Some((&root,&f.root_key)),f.now,"intermediate",extensions).to_der().unwrap();
            assert_eq!(path_result(&rd,&ld,&[rd.clone(),ca],f.now),Err(Rejection::Ca));
        }
        assert_eq!(path_result(&rd,&id,&[rd.clone()],f.now),Err(Rejection::Leaf));
        assert_eq!(path_result(&rd,&ld,&[],f.now),Err(Rejection::Empty));
        assert_eq!(path_result(&rd,&ld,&vec![rd.clone();17],f.now),Err(Rejection::TooLong));
    }
    #[test]
    fn historical_aws_attestation_chain_and_original_cose_signature_verify() {
        use attestation_path::{Primitives,Rejection};
        // Public AWS fixture provenance, hash, capture time and MIT-0 license are adjacent.
        // Historical compatibility evidence, not current hardware acceptance.
        let bytes=include_bytes!("../tests/fixtures/aws-attestation/att_doc_sample.bin");
        use sha2::{Digest,Sha256};
        assert_eq!(Sha256::digest(bytes).as_slice(),crate::config::hex::<32>("c9f773ce17c720028abc33639bb4ba3e61077164bbfa410510e4b545d7d1ebfe").unwrap());
        let envelope=attestation_parser::decode(bytes).unwrap();
        let Value::Map(doc)=serde_cbor::from_slice::<Value>(envelope.payload).unwrap() else {panic!("document map")};
        let Value::Bytes(leaf)=&doc[&Value::Text("certificate".into())] else {panic!("leaf")};
        let Value::Array(bundle)=&doc[&Value::Text("cabundle".into())] else {panic!("bundle")};
        let chain:Vec<Vec<u8>>=bundle.iter().map(|v|match v {Value::Bytes(b)=>b.clone(),_=>panic!("cert")}).collect();
        assert_eq!(doc[&Value::Text("timestamp".into())],Value::Integer(1680004560937));
        let now=1680004560;let root=include_bytes!("../aws-root.der");
        let refs=chain.iter().map(Vec::as_slice).collect();
        let key=attestation_path::verify(&NativeVerifier,root,leaf,&refs,now).unwrap();
        let signed=confined_boundary::attestation_document::signature_structure(envelope.protected,envelope.payload).unwrap();
        let hash=NativeVerifier.hash384(&signed).unwrap();
        assert!(NativeVerifier.verify_signature(key.point(),&hash,envelope.signature));
        let mut signature=envelope.signature.to_vec();signature[0]^=1;
        assert!(!NativeVerifier.verify_signature(key.point(),&hash,&signature));
        assert_eq!(path_result(&[0],leaf,&chain,now),Err(Rejection::Root));
        assert_eq!(path_result(root,leaf,&chain,now+86400),Err(Rejection::Time));
        let mut reordered=chain.clone();reordered.swap(1,2);
        assert_eq!(path_result(root,leaf,&reordered,now),Err(Rejection::PathLength));
        let mut omitted=chain.clone();omitted.remove(2);
        assert_eq!(path_result(root,leaf,&omitted,now),Err(Rejection::Link));
        for index in 1..chain.len() {
            let mut tampered=chain.clone();let n=tampered[index].len();tampered[index][n-1]^=1;
            assert_eq!(path_result(root,leaf,&tampered,now),Err(Rejection::Link));
        }
        let mut tampered=leaf.clone();let n=tampered.len();tampered[n-1]^=1;
        assert_eq!(path_result(root,&tampered,&chain,now),Err(Rejection::Link));
        let c=confined_boundary::attestation_der::decode(leaf).unwrap();
        let mut mismatch=leaf.clone();mismatch[c.algorithm.end-1]^=1;
        assert_eq!(path_result(root,&mismatch,&chain,now),Err(Rejection::Profile));
        // Reproduce why the former X509_STRICT whole-chain primitive rejected genuine AWS bytes.
        use openssl::{stack::Stack,x509::{store::X509StoreBuilder,verify::{X509VerifyFlags,X509VerifyParam},X509StoreContext}};
        let mut store=X509StoreBuilder::new().unwrap();store.add_cert(X509::from_der(root).unwrap()).unwrap();
        let mut params=X509VerifyParam::new().unwrap();params.set_flags(X509VerifyFlags::X509_STRICT).unwrap();params.set_time(now as _);store.set_param(&params).unwrap();
        let mut untrusted=Stack::new().unwrap();for cert in chain.iter().skip(1) {untrusted.push(X509::from_der(cert).unwrap()).unwrap();}
        let mut context=X509StoreContext::new().unwrap();
        let valid=context.init(&store.build(),&X509::from_der(leaf).unwrap(),&untrusted,|c|c.verify_cert()).unwrap();
        assert!(!valid);assert!(matches!(context.error().as_raw(),85|86));
    }

    #[test]
    fn optional_identifier_duplicates_and_wrong_issuer_name_fail_closed() {
        use attestation_path::Rejection;
        let f=Fixture::new();let root=f.root.to_der().unwrap();
        for (oid,value) in [("2.5.29.14",[vec![4,20],vec![1;20]].concat()),
            ("2.5.29.35",[vec![48,22,128,20],vec![1;20]].concat()),("2.5.29.31",vec![48,0])] {
            let mut ex=leaf_extensions();ex.push(raw_extension(oid,false,&value));ex.push(raw_extension(oid,false,&value));
            let leaf=signed_with_extensions(&f.key,Some((&f.root,&f.root_key)),f.now,"leaf",ex).to_der().unwrap();
            assert_eq!(path_result(&root,&leaf,&[root.clone()],f.now),Err(Rejection::Profile));
        }
        let no_ids=vec![raw_extension("2.5.29.19",true,&[48,3,1,1,255]),raw_extension("2.5.29.15",true,&[3,2,2,4])];
        let alternate=signed_with_extensions(&f.root_key,None,f.now,"different issuer",no_ids);
        let mut ex=leaf_extensions();ex.push(raw_extension("2.5.29.35",false,&[vec![48,22,128,20],vec![1;20]].concat()));
        let leaf=signed_with_extensions(&f.key,Some((&alternate,&f.root_key)),f.now,"leaf",ex).to_der().unwrap();
        let alt_der=alternate.to_der().unwrap();
        assert_eq!(path_result(&alt_der,&leaf,&[alt_der.clone()],f.now),Err(Rejection::Link)); // Child AKI requires parent SKI.
        let leaf=signed_with_extensions(&f.key,Some((&alternate,&f.root_key)),f.now,"leaf",leaf_extensions());
        assert!(leaf.verify(&f.root_key).unwrap());
        assert_eq!(path_result(&root,&leaf.to_der().unwrap(),&[root.clone()],f.now),Err(Rejection::Link)); // Exact issuer name.
    }
    #[test]
    fn native_primitive_rejects_infinity_off_curve_points_and_invalid_scalars() {
        use attestation_path::Primitives;
        for point in [vec![],vec![0],vec![4;97],[vec![4],vec![0;96]].concat()] {
            assert!(!NativeVerifier.verify_signature(&point,&[0;48],&[0;96]));
        }
        let f=Fixture::new();let leaf=f.leaf.to_der().unwrap();let profile=attestation_path::profile(&leaf).unwrap();
        let point=&leaf[profile.point.content+1..profile.point.end];
        assert!(!NativeVerifier.verify_signature(point,&[0;48],&[0;96]));
        assert!(!NativeVerifier.verify_signature(point,&[0;48],&[255;96]));
    }

}
