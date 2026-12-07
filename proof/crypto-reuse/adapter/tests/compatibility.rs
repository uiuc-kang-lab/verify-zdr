//! Compare candidate APIs to the actual patched production primitives and
//! execute the production checked NK engine with both primitive adapters.
use confined_boundary::{crypto_bridge, noise_nk::{self, Secret as _}};
use confined_tee::noise::{Primitives as Current, Secret};
use snow::{
    params::{CipherChoice, DHChoice, HashChoice},
    resolvers::{CryptoResolver, DefaultResolver},
    types::{Cipher, Dh, Hash, Random},
};
use zdr_crypto_reuse_adapter::{hash_slices, noise_nonce, open_in_place, seal_in_place};

fn bytes(len: usize, seed: u8) -> Vec<u8> {
    (0..len)
        .map(|i| (i as u8).wrapping_mul(73).wrapping_add(seed))
        .collect()
}
fn current_hash(parts: &[&[u8]]) -> [u8; 32] {
    let mut hash = DefaultResolver.resolve_hash(&HashChoice::SHA256).unwrap();
    hash.reset();
    for part in parts {
        hash.input(part);
    }
    let mut out = [0; 32];
    hash.result(&mut out);
    out
}
fn current_cipher(key: &[u8; 32]) -> Box<dyn Cipher> {
    let mut cipher = DefaultResolver
        .resolve_cipher(&CipherChoice::ChaChaPoly)
        .unwrap();
    cipher.set(key);
    cipher
}

#[test]
fn nonce_encoding_is_noise_little_endian() {
    assert_eq!(noise_nonce(0), [0; 12]);
    assert_eq!(
        noise_nonce(0x0102_0304_0506_0708),
        [0, 0, 0, 0, 8, 7, 6, 5, 4, 3, 2, 1]
    );
    assert_eq!(
        noise_nonce(u64::MAX),
        [0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255]
    );
}

#[test]
fn sha256_known_answer_and_all_splits_at_block_boundaries() {
    assert_eq!(
        hash_slices(&[b"abc"]),
        [
            0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae,
            0x22, 0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61,
            0xf2, 0x00, 0x15, 0xad,
        ]
    );
    assert_eq!(hash_slices(&[]), current_hash(&[]));
    for len in [
        0, 1, 31, 32, 55, 56, 63, 64, 65, 95, 96, 119, 120, 127, 128, 129, 255, 256, 257,
    ] {
        let message = bytes(len, 19);
        let whole = current_hash(&[&message]);
        for split in 0..=len {
            let slices: [&[u8]; 3] = [&message[..split], &[], &message[split..]];
            assert_eq!(hash_slices(&slices), whole, "len={len}, split={split}");
        }
    }
}

#[test]
fn noise_hash_input_shapes_match_current_adapter() {
    // Transcript-prefix updates, HMAC pads, HKDF second-output input, and the
    // service frame limit exercise the exact two-input production interface.
    for left_len in [0, 32, 64] {
        for right_len in [0, 1, 16, 32, 33, 48, 64, 65_519] {
            let left = bytes(left_len, 29);
            let right = bytes(right_len, 47);
            assert_eq!(
                hash_slices(&[&left, &right]),
                current_hash(&[&left, &right])
            );
        }
    }
}

#[test]
fn aead_boundary_lengths_match_and_cross_decrypt() {
    let key = [0x43; 32];
    let cipher = current_cipher(&key);
    for len in [0, 1, 15, 16, 17, 31, 32, 63, 64, 65, 255, 256, 257, 65_519] {
        for ad_len in [0, 1, 15, 16, 17, 32, 64] {
            let plain = bytes(len, 23);
            let ad = bytes(ad_len, 31);
            for nonce in [0, 1, 0x0102_0304_0506_0708, u64::MAX] {
                let mut expected = vec![0; len + 16];
                assert_eq!(cipher.encrypt(nonce, &ad, &plain, &mut expected), len + 16);
                let mut actual = vec![0xa5; len + 16 + 7];
                actual[..len].copy_from_slice(&plain);
                assert_eq!(
                    seal_in_place(&key, nonce, &ad, &mut actual[..len + 16], len).unwrap(),
                    len + 16
                );
                assert_eq!(
                    actual[..len + 16],
                    expected,
                    "len={len}, ad={ad_len}, nonce={nonce}"
                );
                assert_eq!(&actual[len + 16..], &[0xa5; 7]);
                let mut old_plain = vec![0xa5; len + 7];
                assert_eq!(
                    cipher
                        .decrypt(nonce, &ad, &actual[..len + 16], &mut old_plain)
                        .unwrap(),
                    len
                );
                assert_eq!(&old_plain[..len], &plain);
                assert_eq!(&old_plain[len..], &[0xa5; 7]);
                assert_eq!(
                    open_in_place(&key, nonce, &ad, &mut actual[..len + 16]).unwrap(),
                    len
                );
                assert_eq!(&actual[..len], &plain);
            }
        }
    }
}

#[test]
fn invalid_tags_aad_keys_nonces_and_truncation_reject() {
    let key = [0x43; 32];
    let ad = bytes(32, 13);
    let plain = bytes(65, 19);
    let mut valid = vec![0; plain.len() + 16];
    current_cipher(&key).encrypt(0, &ad, &plain, &mut valid);
    let reject = |key: &[u8; 32], nonce: u64, ad: &[u8], input: &[u8]| {
        let mut actual = input.to_vec();
        assert!(open_in_place(key, nonce, ad, &mut actual).is_err());
        // This is an API behavior check, not a proof of native zeroization.
        assert_eq!(
            actual, input,
            "rejected candidate decryption changed its input"
        );
        if input.len() >= 16 {
            let mut old = vec![0xa5; input.len() - 16];
            assert!(
                current_cipher(key)
                    .decrypt(nonce, ad, input, &mut old)
                    .is_err()
            );
        }
    };
    for i in 0..valid.len() {
        let mut bad = valid.clone();
        bad[i] ^= 1;
        reject(&key, 0, &ad, &bad);
    }
    for len in 0..valid.len() {
        reject(&key, 0, &ad, &valid[..len]);
    }
    reject(&[0x44; 32], 0, &ad, &valid);
    reject(&key, 1, &ad, &valid);
    reject(&key, 0, &bytes(32, 14), &valid);
}

#[test]
fn insufficient_capacity_matches_published_partial_write_behavior() {
    let key = [0x43; 32];
    for len in [0, 1, 16, 64, 65] {
        let plain = bytes(len, 17);
        let mut full = vec![0; len + 16];
        full[..len].copy_from_slice(&plain);
        seal_in_place(&key, 0, &[], &mut full, len).unwrap();
        for room in 0..16 {
            let mut short = vec![0xa5; len + room];
            short[..len].copy_from_slice(&plain);
            assert!(seal_in_place(&key, 0, &[], &mut short, len).is_err());
            assert_eq!(&short[..len], &full[..len]);
            assert!(short[len..].iter().all(|b| *b == 0xa5));
        }
    }
    let mut invalid = [0xa5; 8];
    assert!(seal_in_place(&key, 0, &[], &mut invalid, 9).is_err());
    assert_eq!(invalid, [0xa5; 8]);
}

struct FixedRandom([u8; 32]);
impl Random for FixedRandom {
    fn try_fill_bytes(&mut self, out: &mut [u8]) -> Result<(), snow::Error> {
        if out.len() != 32 {
            return Err(snow::Error::Rng);
        }
        out.copy_from_slice(&self.0);
        Ok(())
    }
}
struct FixedResolver([u8; 32]);
impl CryptoResolver for FixedResolver {
    fn resolve_rng(&self) -> Option<Box<dyn Random>> {
        Some(Box::new(FixedRandom(self.0)))
    }
    fn resolve_dh(&self, choice: &DHChoice) -> Option<Box<dyn Dh>> {
        DefaultResolver.resolve_dh(choice)
    }
    fn resolve_hash(&self, choice: &HashChoice) -> Option<Box<dyn Hash>> {
        DefaultResolver.resolve_hash(choice)
    }
    fn resolve_cipher(&self, choice: &CipherChoice) -> Option<Box<dyn Cipher>> {
        DefaultResolver.resolve_cipher(choice)
    }
}
fn current(seed: u8) -> Current {
    Current::new(Box::new(FixedResolver([seed; 32]))).unwrap()
}

// Only hashes/AEAD change. Secrets, deterministic test entropy, DH and explicit
// output wiping delegate to production adapters. Candidate internal state is
// NOT thereby proved erased, and this type is compiled only for tests.
struct Candidate(Current);
struct NativeInPlace<'a>(&'a mut Current);
impl crypto_bridge::InPlace for NativeInPlace<'_> {
    fn encrypt(&mut self,key:&[u8;32],nonce:u64,ad:&[u8],bytes:&mut[u8],len:usize) {
        assert_eq!(seal_in_place(key,nonce,ad,bytes,len).unwrap(),len+16);
    }
    fn decrypt(&mut self,key:&[u8;32],nonce:u64,ad:&[u8],bytes:&mut[u8])->Option<usize> {
        open_in_place(key,nonce,ad,bytes).ok()
    }
    fn wipe(&mut self,bytes:&mut[u8]) { noise_nk::Primitives::wipe(self.0,bytes); }
}
impl noise_nk::Primitives for Candidate {
    type Secret = Secret;
    fn import(&mut self, bytes: &[u8; 32]) -> Secret {
        self.0.import(bytes)
    }
    fn generate(&mut self) -> Option<Secret> {
        self.0.generate()
    }
    fn hash(&mut self, left: &[u8], right: &[u8]) -> Secret {
        Secret::from_bytes(&hash_slices(&[left, right]))
    }
    fn public(&mut self, private: &Secret) -> [u8; 32] {
        self.0.public(private)
    }
    fn dh(&mut self, private: &Secret, peer: &[u8; 32]) -> Option<Secret> {
        self.0.dh(private, peer)
    }
    fn seal(&mut self, key: &Secret, nonce: u64, ad: &[u8], plain: &[u8], out: &mut [u8]) -> usize {
        crypto_bridge::seal(&mut NativeInPlace(&mut self.0),key.bytes(),nonce,ad,plain,out).unwrap()
    }
    fn open(
        &mut self,
        key: &Secret,
        nonce: u64,
        ad: &[u8],
        cipher: &[u8],
        out: &mut [u8],
    ) -> Option<usize> {
        crypto_bridge::open(&mut NativeInPlace(&mut self.0),key.bytes(),nonce,ad,cipher,out)
    }
    fn wipe(&mut self, bytes: &mut [u8]) {
        self.0.wipe(bytes);
    }
}

fn exchange<P: noise_nk::Primitives, Q: noise_nk::Primitives>(
    initiator: P,
    mut responder: Q,
    private_bytes: &[u8; 32],
    binding: &[u8; 32],
    plain: &[u8],
) -> ([u8; 48], [u8; 48], Vec<u8>, Vec<u8>) {
    let private = responder.import(private_bytes);
    let public = responder.public(&private);
    let server = noise_nk::responder(responder, private, binding);
    let mut first = [0; 48];
    let mut second = [0; 48];
    let client = noise_nk::initiate(initiator, &public, binding, &mut first).unwrap();
    let mut server = noise_nk::finish_responder(server, &first, &mut second).unwrap();
    let mut client = noise_nk::finish_initiator(client, &second).unwrap();
    let mut request = vec![0; plain.len() + 16];
    assert_eq!(
        client.seal_once(plain, &mut request).unwrap(),
        request.len()
    );
    let mut recovered = vec![0; plain.len()];
    assert_eq!(
        server.open_once(&request, &mut recovered).unwrap(),
        plain.len()
    );
    assert_eq!(&recovered, plain);
    let mut response = vec![0; plain.len() + 16];
    assert_eq!(
        server.seal_once(plain, &mut response).unwrap(),
        response.len()
    );
    assert_eq!(
        client.open_once(&response, &mut recovered).unwrap(),
        plain.len()
    );
    assert_eq!(&recovered, plain);
    // The production engine permits each direction only once.
    assert!(client.seal_once(plain, &mut request).is_err());
    (first, second, request, response)
}

#[test]
fn checked_noise_engine_transcripts_and_transport_match() {
    for seed in 1..=16 {
        for len in [0, 1, 16, 63, 64, 65, 1024, 65_519] {
            let plain = bytes(len, seed);
            let private = [seed + 17; 32];
            let binding = [seed + 33; 32];
            let old = exchange(current(seed), current(seed + 1), &private, &binding, &plain);
            let new = exchange(
                Candidate(current(seed)),
                Candidate(current(seed + 1)),
                &private,
                &binding,
                &plain,
            );
            assert_eq!(old, new, "seed={seed}, len={len}");
        }
    }
}

#[test]
fn checked_noise_hmac_hkdf_match_with_candidate_hash() {
    for seed in 0..16 {
        for len in [0, 1, 32, 33, 64, 65, 257] {
            let input = bytes(len, seed);
            let mut old = current(seed);
            let mut new = Candidate(current(seed));
            let key = Secret::from_bytes(&[seed; 32]);
            assert_eq!(
                noise_nk::hmac(&mut old, &key, &input).bytes(),
                noise_nk::hmac(&mut new, &key, &input).bytes()
            );
            let a = noise_nk::hkdf(&mut old, &key, &input);
            let b = noise_nk::hkdf(&mut new, &key, &input);
            assert_eq!(a.0.bytes(), b.0.bytes());
            assert_eq!(a.1.bytes(), b.1.bytes());
        }
    }
}

#[test]
fn mixed_backends_interoperate() {
    let plain = bytes(257, 17);
    let expected = exchange(current(1), current(2), &[3; 32], &[4; 32], &plain);
    assert_eq!(
        exchange(
            Candidate(current(1)),
            current(2),
            &[3; 32],
            &[4; 32],
            &plain
        ),
        expected
    );
    assert_eq!(
        exchange(
            current(1),
            Candidate(current(2)),
            &[3; 32],
            &[4; 32],
            &plain
        ),
        expected
    );
}

#[test]
fn candidate_checked_channel_rejects_and_wipes_failed_plaintext() {
    let mut primitive = Candidate(current(2));
    let private = noise_nk::Primitives::import(&mut primitive, &[3; 32]);
    let public = noise_nk::Primitives::public(&mut primitive, &private);
    let server = noise_nk::responder(primitive, private, &[4; 32]);
    let mut first = [0; 48];
    let mut second = [0; 48];
    let client = noise_nk::initiate(Candidate(current(1)), &public, &[4; 32], &mut first).unwrap();
    let mut server = noise_nk::finish_responder(server, &first, &mut second).unwrap();
    let mut client = noise_nk::finish_initiator(client, &second).unwrap();
    let mut request = [0; 48];
    client.seal_once(&[5; 32], &mut request).unwrap();
    let valid = request;
    request[47] ^= 1;
    let mut output = [0xa5; 64];
    assert!(server.open_once(&request, &mut output).is_err());
    assert_eq!(output, [0; 64]);
    assert!(server.open_once(&valid, &mut output).is_err());
    assert_eq!(output, [0; 64]);
}
