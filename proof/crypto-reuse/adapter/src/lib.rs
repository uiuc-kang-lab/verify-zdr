//! Source/API compatibility pilot; these functions have no machine-code proof.
#![forbid(unsafe_code)]

use chacha20poly1305::{
    ChaCha20Poly1305, KeyInit,
    aead::{AeadInOut, Buffer, Error},
};
use sha2::{Digest, Sha256};

/// The Noise ChaChaPoly nonce: four zero bytes followed by a little-endian u64.
pub fn noise_nonce(nonce: u64) -> [u8; 12] {
    let mut result = [0; 12];
    result[4..].copy_from_slice(&nonce.to_le_bytes());
    result
}

/// The `sha256_digest_slices` wrapper's new/update/finalize API sequence.
pub fn hash_slices(slices: &[&[u8]]) -> [u8; 32] {
    let mut hasher = Sha256::new();
    for part in slices {
        hasher.update(part);
    }
    hasher.finalize().into()
}

/// Safe typed counterpart of the published caller-owned in-place buffer.
/// The published wrapper takes raw pointers, lengths and capacities instead.
struct SliceBuffer<'a> {
    bytes: &'a mut [u8],
    len: usize,
}

impl AsRef<[u8]> for SliceBuffer<'_> {
    fn as_ref(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}
impl AsMut<[u8]> for SliceBuffer<'_> {
    fn as_mut(&mut self) -> &mut [u8] {
        &mut self.bytes[..self.len]
    }
}
impl Buffer for SliceBuffer<'_> {
    fn extend_from_slice(&mut self, other: &[u8]) -> Result<(), Error> {
        let end = self.len.checked_add(other.len()).ok_or(Error)?;
        self.bytes
            .get_mut(self.len..end)
            .ok_or(Error)?
            .copy_from_slice(other);
        self.len = end;
        Ok(())
    }
    fn truncate(&mut self, len: usize) {
        self.len = self.len.min(len);
    }
}

/// Call the published encryption API sequence, including its insufficient-room
/// behavior: encryption can change the message before tag append fails.
pub fn seal_in_place(
    key: &[u8; 32],
    nonce: u64,
    ad: &[u8],
    bytes: &mut [u8],
    len: usize,
) -> Result<usize, Error> {
    if len > bytes.len() {
        return Err(Error);
    }
    let cipher = ChaCha20Poly1305::new(key.into());
    let mut buffer = SliceBuffer { bytes, len };
    cipher.encrypt_in_place(&noise_nonce(nonce).into(), ad, &mut buffer)?;
    Ok(buffer.len)
}

/// Call the published decryption API sequence. Invalid tags and inputs shorter
/// than 16 bytes are rejected; successful output remains in the buffer prefix.
pub fn open_in_place(
    key: &[u8; 32],
    nonce: u64,
    ad: &[u8],
    bytes: &mut [u8],
) -> Result<usize, Error> {
    let cipher = ChaCha20Poly1305::new(key.into());
    let len = bytes.len();
    let mut buffer = SliceBuffer { bytes, len };
    cipher.decrypt_in_place(&noise_nonce(nonce).into(), ad, &mut buffer)?;
    Ok(buffer.len)
}
