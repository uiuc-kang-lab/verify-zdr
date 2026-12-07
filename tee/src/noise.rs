//! Native primitive implementations for the checked fixed-profile NK engine.
//!
//! These adapters retain the resolver API and the pinned Snow primitive
//! implementations. Snow's handshake/transport state machine is not used here.
//! Primitive arithmetic, resolver honesty, entropy quality and zeroize/compiler
//! behavior remain explicit obligations; the checked core supplies byte order,
//! HMAC/HKDF construction, state transitions, zero-DH rejection and nonce use.
use confined_boundary::{noise_nk,noise_encoding};
use snow::{
    params::{CipherChoice, DHChoice, HashChoice},
    resolvers::BoxedCryptoResolver,
    types::{Cipher, Dh, Hash, Random},
};
use zeroize::Zeroizing;

pub struct Secret(Zeroizing<[u8; 32]>);
impl noise_nk::Secret for Secret {
    fn bytes(&self) -> &[u8; 32] { &self.0 }
}
impl Secret {
    pub fn from_bytes(bytes: &[u8; 32]) -> Self { Self(Zeroizing::new(*bytes)) }
}
pub struct Primitives {
    rng: Box<dyn Random>,
    dh: Box<dyn Dh>,
    hash: Box<dyn Hash>,
    cipher: Box<dyn Cipher>,
}
impl Primitives {
    pub fn new(resolver: BoxedCryptoResolver) -> Option<Self> {
        let rng = resolver.resolve_rng()?;
        let dh = resolver.resolve_dh(&DHChoice::Curve25519)?;
        let hash = resolver.resolve_hash(&HashChoice::SHA256)?;
        let cipher = resolver.resolve_cipher(&CipherChoice::ChaChaPoly)?;
        if dh.name() != "25519" || dh.pub_len() != 32 || dh.priv_len() != 32 || dh.dh_len() != 32
            || hash.name() != "SHA256" || hash.hash_len() != 32 || hash.block_len() != 64
            || cipher.name() != "ChaChaPoly" {
            return None;
        }
        Some(Self { rng, dh, hash, cipher })
    }
    pub fn keypair(&mut self) -> Option<(Secret, [u8; 32])> {
        noise_nk::generate_keypair(self)
    }
}
impl noise_nk::Primitives for Primitives {
    type Secret = Secret;
    fn import(&mut self, bytes: &[u8; 32]) -> Secret { Secret::from_bytes(bytes) }
    fn generate(&mut self) -> Option<Secret> {
        let mut bytes = Zeroizing::new([0; 32]);
        self.rng.try_fill_bytes(&mut bytes[..]).ok()?;
        Some(Secret(bytes))
    }
    fn hash(&mut self, left: &[u8], right: &[u8]) -> Secret {
        self.hash.reset();
        self.hash.input(left);
        self.hash.input(right);
        let mut result = Zeroizing::new([0; 32]);
        self.hash.result(&mut result[..]);
        Secret(result)
    }
    fn public(&mut self, private: &Secret) -> [u8; 32] {
        let clamped = Zeroizing::new(noise_encoding::clamp(&private.0));
        self.dh.set(&clamped[..]);
        let mut public = [0; 32];
        public.copy_from_slice(self.dh.pubkey());
        self.dh.set(&[0;32]);
        public
    }
    fn dh(&mut self, private: &Secret, peer: &[u8; 32]) -> Option<Secret> {
        let clamped = Zeroizing::new(noise_encoding::clamp(&private.0));
        self.dh.set(&clamped[..]);
        let mut shared = Zeroizing::new([0; 32]);
        let result = self.dh.dh(peer, &mut shared[..]);
        self.dh.set(&[0;32]);
        result.ok()?;
        Some(Secret(shared))
    }
    fn seal(&mut self, key: &Secret, nonce: u64, ad: &[u8], plain: &[u8], output: &mut [u8]) -> usize {
        self.cipher.set(&key.0);
        let n = self.cipher.encrypt(nonce, ad, plain, output);
        self.cipher.set(&[0;32]);
        assert_eq!(n, plain.len() + 16, "primitive encryption contract violated");
        n
    }
    fn open(&mut self, key: &Secret, nonce: u64, ad: &[u8], cipher: &[u8], output: &mut [u8]) -> Option<usize> {
        self.cipher.set(&key.0);
        let result = self.cipher.decrypt(nonce, ad, cipher, output);
        self.cipher.set(&[0;32]);
        let n = result.ok()?;
        assert_eq!(n, cipher.len() - 16, "primitive decryption contract violated");
        Some(n)
    }
    fn wipe(&mut self, bytes: &mut [u8]) { crate::memory::clear_bytes(bytes); }
}
