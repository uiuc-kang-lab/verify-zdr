//! Executable differential evidence, not a universal implementation proof.
//!
//! The reference implements transcript scheduling, HMAC/HKDF and key direction
//! independently of Snow's protocol engine. The underlying DH and AEAD primitives
//! are deliberately shared: this test makes no claim to verify those primitives.
#[cfg(test)]
mod tests {
    use confined_tee::channel::NOISE_PROTOCOL;
    use sha2::{Digest, Sha256};
    use snow::{
        params::{CipherChoice, DHChoice},
        resolvers::{CryptoResolver, DefaultResolver},
        Builder, HandshakeState,
    };
    use confined_boundary::{client, server, handshake, composition::Transport};

    struct FixedRandom([u8; 32]);
    impl snow::types::Random for FixedRandom {
        fn try_fill_bytes(&mut self, out: &mut [u8]) -> Result<(), snow::Error> {
            assert_eq!(out.len(), 32, "fixture supports only the X25519 seed request");
            out.copy_from_slice(&self.0); Ok(())
        }
    }
    struct FixedResolver([u8; 32]);
    impl CryptoResolver for FixedResolver {
        fn resolve_rng(&self) -> Option<Box<dyn snow::types::Random>> { Some(Box::new(FixedRandom(self.0))) }
        fn resolve_dh(&self, c: &DHChoice) -> Option<Box<dyn snow::types::Dh>> { DefaultResolver.resolve_dh(c) }
        fn resolve_cipher(&self, c: &CipherChoice) -> Option<Box<dyn snow::types::Cipher>> { DefaultResolver.resolve_cipher(c) }
        fn resolve_hash(&self, c: &snow::params::HashChoice) -> Option<Box<dyn snow::types::Hash>> { DefaultResolver.resolve_hash(c) }
    }
    struct UnusedEvidence;
    impl confined_tee::channel::EvidenceVerifier for UnusedEvidence {
        fn verify(&mut self, _: &[u8]) -> Result<confined_tee::policy::VerifiedEvidence, confined_tee::channel::Error> {
            panic!("this differential test does not test attestation")
        }
    }
    impl confined_tee::channel::EvidenceProvider for UnusedEvidence {
        fn evidence(&mut self, _: [u8;32]) -> Result<Vec<u8>, confined_tee::channel::Error> {
            panic!("this differential test does not test attestation")
        }
    }

    fn production_client(sr_pub: &[u8;32], ei: &[u8;32], prologue: &[u8;32]) -> confined_tee::channel::NoiseHandshake {
        let mut verifier = UnusedEvidence;
        let mut primitive = confined_tee::channel::client_primitives(&mut verifier, Box::new(FixedResolver(*ei)));
        client::Primitives::build_initiator(&mut primitive, sr_pub, prologue).unwrap()
    }
    fn production_server(sr: &[u8;32], er: &[u8;32], prologue: &[u8;32]) -> confined_tee::channel::NoiseHandshake {
        let mut provider = UnusedEvidence;
        let mut primitive = confined_tee::channel::server_primitives(&mut provider, Box::new(FixedResolver(*er))).unwrap();
        server::Primitives::build_responder(&mut primitive, confined_tee::noise::Secret::from_bytes(sr), &public(sr), prologue).unwrap()
    }

    fn hash(parts: &[&[u8]]) -> [u8; 32] {
        let mut h = Sha256::new();
        for p in parts { h.update(p); }
        h.finalize().into()
    }

    fn hmac(key: &[u8; 32], data: &[u8]) -> [u8; 32] {
        let mut ipad = [0x36; 64];
        let mut opad = [0x5c; 64];
        for i in 0..32 { ipad[i] ^= key[i]; opad[i] ^= key[i]; }
        hash(&[&opad, &hash(&[&ipad, data])])
    }

    fn hkdf(ck: &[u8; 32], input: &[u8]) -> ([u8; 32], [u8; 32]) {
        let extracted = hmac(ck, input);
        let first = hmac(&extracted, &[1]);
        let mut second_input = first.to_vec();
        second_input.push(2);
        (first, hmac(&extracted, &second_input))
    }

    fn public(secret: &[u8; 32]) -> [u8; 32] {
        let mut dh = DefaultResolver.resolve_dh(&DHChoice::Curve25519).unwrap();
        dh.set(secret);
        dh.pubkey().try_into().unwrap()
    }

    fn dh(secret: &[u8; 32], peer: &[u8; 32]) -> [u8; 32] {
        let mut dh = DefaultResolver.resolve_dh(&DHChoice::Curve25519).unwrap();
        dh.set(secret);
        let mut output = [0; 32];
        dh.dh(peer, &mut output).unwrap();
        output
    }

    fn encrypt(key: &[u8; 32], nonce: u64, ad: &[u8], plaintext: &[u8]) -> Vec<u8> {
        let mut cipher = DefaultResolver.resolve_cipher(&CipherChoice::ChaChaPoly).unwrap();
        cipher.set(key);
        let mut ciphertext = vec![0; plaintext.len() + 16];
        assert_eq!(cipher.encrypt(nonce, ad, plaintext, &mut ciphertext), ciphertext.len());
        ciphertext
    }

    struct Reference {
        first: Vec<u8>, second: Vec<u8>, hash_after_first: [u8; 32],
        final_hash: [u8; 32], initiator_send: [u8; 32], responder_send: [u8; 32],
    }

    fn reference(sr: &[u8; 32], ei: &[u8; 32], er: &[u8; 32],
                 prologue: &[u8], wrong_initial_ck: bool) -> Reference {
        assert_eq!(NOISE_PROTOCOL, "Noise_NK_25519_ChaChaPoly_SHA256");
        let name: [u8; 32] = NOISE_PROTOCOL.as_bytes().try_into().unwrap();
        let sr_pub = public(sr);
        let ei_pub = public(ei);
        let er_pub = public(er);
        let h1 = hash(&[&hash(&[&name, prologue]), &sr_pub]);
        let h2 = hash(&[&h1, &ei_pub]);
        let ck0 = if wrong_initial_ck { h1 } else { name };
        let (ck1, key1) = hkdf(&ck0, &dh(ei, &sr_pub));
        let tag1 = encrypt(&key1, 0, &h2, &[]);
        let h3 = hash(&[&h2, &tag1]);
        let mut first = ei_pub.to_vec(); first.extend(&tag1);
        let h4 = hash(&[&h3, &er_pub]);
        let (ck2, key2) = hkdf(&ck1, &dh(er, &ei_pub));
        let tag2 = encrypt(&key2, 0, &h4, &[]);
        let h5 = hash(&[&h4, &tag2]);
        let mut second = er_pub.to_vec(); second.extend(&tag2);
        let (initiator_send, responder_send) = hkdf(&ck2, &[]);
        Reference { first, second, hash_after_first: h3, final_hash: h5,
            initiator_send, responder_send }
    }

    fn initiator(sr_pub: &[u8; 32], ei: &[u8; 32], prologue: &[u8]) -> HandshakeState {
        Builder::with_resolver(NOISE_PROTOCOL.parse().unwrap(), Box::new(DefaultResolver))
            .remote_public_key(sr_pub).unwrap().prologue(prologue).unwrap()
            .fixed_ephemeral_key_for_testing_only(ei).build_initiator().unwrap()
    }

    fn responder(sr: &[u8; 32], er: &[u8; 32], prologue: &[u8]) -> HandshakeState {
        Builder::with_resolver(NOISE_PROTOCOL.parse().unwrap(), Box::new(DefaultResolver))
            .local_private_key(sr).unwrap().prologue(prologue).unwrap()
            .fixed_ephemeral_key_for_testing_only(er).build_responder().unwrap()
    }

    fn fixture(case: u32, label: &[u8]) -> [u8; 32] {
        hash(&[b"zdr-noise-test-only", &case.to_le_bytes(), label])
    }

    #[test]
    fn exact_profile_transcript_and_directional_transport() {
        for case in 0..128u32 {
            let sr = fixture(case, b"static");
            let ei = fixture(case, b"initiator ephemeral");
            let er = fixture(case, b"responder ephemeral");
            let prologue = fixture(case, b"public attestation binding");
            let expected = reference(&sr, &ei, &er, &prologue, false);
            let mut i = initiator(&public(&sr), &ei, &prologue);
            let mut r = responder(&sr, &er, &prologue);
            let mut first = [0; 48]; let mut second = [0; 48]; let mut empty = [0; 1];
            assert_eq!(i.write_message(&[], &mut first).unwrap(), 48);
            assert_eq!(first.as_slice(), expected.first);
            assert_eq!(i.get_handshake_hash(), expected.hash_after_first);
            assert_eq!(r.read_message(&first, &mut empty).unwrap(), 0);
            assert_eq!(r.get_handshake_hash(), expected.hash_after_first);
            assert_eq!(r.write_message(&[], &mut second).unwrap(), 48);
            assert_eq!(second.as_slice(), expected.second);
            assert_eq!(i.read_message(&second, &mut empty).unwrap(), 0);
            assert_eq!(i.get_handshake_hash(), expected.final_hash);
            assert_eq!(r.get_handshake_hash(), expected.final_hash);
            let mut i = i.into_transport_mode().unwrap();
            let mut r = r.into_transport_mode().unwrap();
            assert_eq!((i.sending_nonce(), i.receiving_nonce(), r.sending_nonce(), r.receiving_nonce()), (0,0,0,0));
            for direction in 0..2 {
                let plaintext: Vec<_> = (0..(case as usize * 13 % 1025))
                    .map(|x| (x as u8).wrapping_add(case as u8)).collect();
                let key = if direction == 0 { expected.initiator_send } else { expected.responder_send };
                let other_key = if direction == 0 { expected.responder_send } else { expected.initiator_send };
                let (sender, receiver) = if direction == 0 { (&mut i, &mut r) } else { (&mut r, &mut i) };
                let mut actual = vec![0; plaintext.len() + 16];
                assert_eq!(sender.write_message(&plaintext, &mut actual).unwrap(), actual.len());
                assert_eq!(actual, encrypt(&key, 0, &[], &plaintext));
                assert_ne!(actual, encrypt(&other_key, 0, &[], &plaintext), "swapped Split outputs must be detected");
                assert_ne!(actual, encrypt(&key, 1, &[], &plaintext), "wrong nonce must be detected");
                assert_ne!(actual, encrypt(&key, 0, b"unexpected AD", &plaintext), "wrong AD must be detected");
                let mut decoded = vec![0; plaintext.len()];
                assert_eq!(receiver.read_message(&actual, &mut decoded).unwrap(), plaintext.len());
                assert_eq!(decoded, plaintext);
                assert_eq!(sender.sending_nonce(), 1);
                assert_eq!(receiver.receiving_nonce(), 1);
            }
            assert_ne!(expected.first, reference(&sr, &ei, &er, &prologue, true).first,
                "confusing initial h and ck must be detected");
            assert_ne!(expected.first, reference(&sr, &ei, &er, &[], false).first,
                "omitting public prologue must be detected");
            let wrong_context = fixture(case, b"different public binding");
            assert!(responder(&sr, &er, &wrong_context).read_message(&first, &mut empty).is_err());
        }
    }

    #[test]
    fn production_wrappers_match_reference_and_reject_nonempty_handshakes() {
        for case in 0..128u32 {
            let sr = fixture(case, b"static");
            let ei = fixture(case, b"initiator ephemeral");
            let er = fixture(case, b"responder ephemeral");
            let prologue = fixture(case, b"public attestation binding");
            let expected = reference(&sr, &ei, &er, &prologue, false);
            let mut first = [0;48]; let mut second = [0;48];
            let client = handshake::initiate(production_client(&public(&sr), &ei, &prologue), &mut first).unwrap();
            let mut server = handshake::finish_server(production_server(&sr, &er, &prologue), &first, &mut second).unwrap();
            let mut client = handshake::finish_client(client, &second).unwrap();
            assert_eq!(first.as_slice(), expected.first);
            assert_eq!(second.as_slice(), expected.second);
            let mut request = vec![0; 35];
            let mut response = vec![0; 38];
            assert_eq!(client.seal(b"application request", &mut request).unwrap(), 35);
            assert_eq!(request, encrypt(&expected.initiator_send, 0, &[], b"application request"));
            let mut decoded_request = [0;19];
            assert_eq!(server.open(&request, &mut decoded_request).unwrap(), 19);
            assert_eq!(&decoded_request, b"application request");
            assert_eq!(server.seal(b"application response!!", &mut response).unwrap(), 38);
            assert_eq!(response, encrypt(&expected.responder_send, 0, &[], b"application response!!"));
            let mut decoded_response = [0;22];
            assert_eq!(client.open(&response, &mut decoded_response).unwrap(), 22);
            assert_eq!(&decoded_response, b"application response!!");
            assert!(client.seal(b"application request", &mut request).is_err(), "production nonce budget must be exhausted");
            assert!(server.open(&request, &mut decoded_request).is_err());
            assert!(server.seal(b"application response!!", &mut response).is_err());
            assert!(client.open(&response, &mut decoded_response).is_err());

            let mut nonempty_first = [0;49];
            initiator(&public(&sr), &ei, &prologue).write_message(b"x", &mut nonempty_first).unwrap();
            assert!(handshake::finish_server(production_server(&sr, &er, &prologue), &nonempty_first, &mut second).is_none());
            let client = handshake::initiate(production_client(&public(&sr), &ei, &prologue), &mut first).unwrap();
            let mut adversarial_responder = responder(&sr, &er, &prologue);
            adversarial_responder.read_message(&first, &mut [0;1]).unwrap();
            let mut nonempty_second = [0;49];
            adversarial_responder.write_message(b"x", &mut nonempty_second).unwrap();
            assert!(handshake::finish_client(client, &nonempty_second).is_none());
        }
    }

    #[test]
    fn checked_core_rejects_low_order_peers_and_burns_failed_operations() {
        use confined_boundary::handshake::Crypto;
        let sr=fixture(900,b"static"); let ei=fixture(900,b"initiator");
        let er=fixture(900,b"responder"); let prologue=fixture(900,b"binding");
        for peer in [[0u8;32], {let mut x=[0u8;32];x[0]=1;x}] {
            let mut client=production_client(&peer,&ei,&prologue);
            assert!(client.write_empty(&mut [0;48]).is_err());
            assert!(client.write_empty(&mut [0;48]).is_err());
            assert!(client.into_transport().is_none());
        }
        let mut first=[0;48]; let mut second=[0;48];
        let client=handshake::initiate(production_client(&public(&sr),&ei,&prologue),&mut first).unwrap();
        let mut malformed=first;malformed[47]^=1;
        let mut server=production_server(&sr,&er,&prologue);
        assert!(server.read(&malformed).is_err());
        assert!(server.read(&first).is_err(),"failed authentication consumes the handshake");
        assert!(server.into_transport().is_none());
        let mut server=handshake::finish_server(production_server(&sr,&er,&prologue),&first,&mut second).unwrap();
        let mut client=handshake::finish_client(client,&second).unwrap();
        let mut encrypted=[0;19];client.seal(b"abc",&mut encrypted).unwrap();
        encrypted[18]^=1;
        let mut plaintext=[0x7c;17];
        assert!(server.open(&encrypted,&mut plaintext).is_err());
        assert_eq!(plaintext,[0;17],"all destination bytes are cleared on failure");
        assert!(server.seal(b"x",&mut [0;17]).is_err(),"receive failure poisons both directions");
        assert!(server.open(&encrypted,&mut plaintext).is_err());
        assert!(client.open(&[0;15],&mut plaintext).is_err());
        assert_eq!(plaintext,[0;17]);
    }

}
