//! Authenticate an owned copy of an artifact read from untrusted storage.
//!
//! The allocator must actually reside inside the selected TEE's protected
//! boundary. A backend adapting host I/O must validate its untrusted FFI lengths
//! and pointers and copy bytes safely before implementing `Read`; this helper
//! does not validate raw host pointers. The source is never used as a mapping or
//! borrowed model backing after verification, avoiding a later host mutation
//! between authentication and use of the copied artifact.
//!
//! This loader makes one full private artifact allocation, in addition to any
//! host transport staging. It is neither zero-copy nor an inference adapter.

use crate::memory::SecretBuffer;
use confined_boundary::artifact_loader::{self as checked, Buffer, Primitives};
use core::fmt;
use sha2::{Digest, Sha256};
use std::io::{self, Read};
use zeroize::Zeroizing;

/// Failures contain classifications, never the artifact or host error strings.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ArtifactError {
    Empty,
    TooLarge { expected: usize, maximum: usize },
    Truncated,
    TrailingBytes,
    ReadFailed(io::ErrorKind),
    DigestMismatch,
}

impl fmt::Display for ArtifactError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => f.write_str("artifact length must be nonzero"),
            Self::TooLarge { expected, maximum } => write!(
                f,
                "artifact length {expected} exceeds the {maximum}-byte limit"
            ),
            Self::Truncated => f.write_str("artifact is shorter than its expected length"),
            Self::TrailingBytes => f.write_str("artifact exceeds its expected length"),
            Self::ReadFailed(_) => f.write_str("artifact read failed"),
            Self::DigestMismatch => f.write_str("artifact digest does not match"),
        }
    }
}

impl std::error::Error for ArtifactError {}

/// Immutable owned bytes authenticated against a caller-supplied SHA-256 digest.
///
/// The expected digest must originate from the trusted deployment policy.
/// Authentication against a digest supplied by the same untrusted source would
/// provide no integrity guarantee. Normal drop overwrites the owned allocation
/// through `SecretBuffer`; the buffer's physical-erasure and abort limitations
/// still apply. The digest itself is public deployment metadata.
pub struct AuthenticatedArtifact {
    inner: checked::Authenticated<SecretBuffer>,
}

impl AuthenticatedArtifact {
    pub fn bytes(&self) -> &[u8] {
        self.inner.bytes()
    }

    pub fn len(&self) -> usize {
        self.inner.bytes().len()
    }

    pub fn is_empty(&self) -> bool {
        self.inner.bytes().is_empty()
    }

    pub fn digest(&self) -> [u8; 32] {
        self.inner.digest()
    }
}

impl fmt::Debug for AuthenticatedArtifact {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AuthenticatedArtifact")
            .field("len", &self.len())
            .finish_non_exhaustive()
    }
}

impl Buffer for SecretBuffer {
    fn bytes(&self) -> &[u8] { self.as_slice() }
}

// These are the narrow native operations used by the checked loader. The
// allocator, file read, SHA-256 and zeroize behavior remain explicit premises;
// length/retry/EOF/hash-acceptance decisions are in the checked source.
struct NativeReader<'a, R>(&'a mut R);
fn read_step(result: io::Result<usize>) -> checked::Read<io::ErrorKind> {
    match result {
        Ok(n) => checked::Read::Progress(n),
        Err(error) if error.kind() == io::ErrorKind::Interrupted => checked::Read::Interrupted,
        Err(error) => checked::Read::Failed(error.kind()),
    }
}
impl<R: Read> Primitives for NativeReader<'_, R> {
    type Buffer = SecretBuffer;
    type Error = io::ErrorKind;
    fn allocate(&mut self, len: usize) -> SecretBuffer { SecretBuffer::new(len) }
    fn read_once(&mut self, buffer: &mut SecretBuffer, offset: usize) -> checked::Read<io::ErrorKind> {
        read_step(self.0.read(&mut buffer.as_mut_slice()[offset..]))
    }
    fn probe_once(&mut self) -> checked::Read<io::ErrorKind> {
        let mut trailing = Zeroizing::new([0u8; 1]);
        read_step(self.0.read(trailing.as_mut()))
    }
    fn hash(&mut self, buffer: &SecretBuffer) -> [u8; 32] {
        Sha256::digest(buffer.as_slice()).into()
    }
    fn clear(&mut self, buffer: &mut SecretBuffer) { buffer.clear(); }
}

fn native_error(error: checked::Error<io::ErrorKind>) -> ArtifactError {
    match error {
        checked::Error::Empty => ArtifactError::Empty,
        checked::Error::TooLarge { expected, maximum } => ArtifactError::TooLarge { expected, maximum },
        checked::Error::Truncated => ArtifactError::Truncated,
        checked::Error::TrailingBytes => ArtifactError::TrailingBytes,
        checked::Error::ReadFailed(io::ErrorKind::UnexpectedEof) => ArtifactError::Truncated,
        checked::Error::ReadFailed(kind) | checked::Error::ProbeFailed(kind) => ArtifactError::ReadFailed(kind),
        checked::Error::DigestMismatch => ArtifactError::DigestMismatch,
    }
}

/// Read an exact-length artifact, authenticate its private copy, then expose it.
///
/// `expected_len`, `maximum_len`, and `expected_sha256` must come from trusted
/// configuration. Length is checked before allocation or reading. After copying
/// `expected_len` bytes, a one-byte probe rejects trailing data. The probe can
/// block on a source that does not report EOF; availability is outside this
/// helper's guarantees. Allocation failure follows `SecretBuffer::new` semantics.
/// Every error after allocation drops and clears the private copy.
pub fn authenticate_private_copy<R: Read>(
    reader: &mut R,
    expected_len: usize,
    maximum_len: usize,
    expected_sha256: [u8; 32],
) -> Result<AuthenticatedArtifact, ArtifactError> {
    let inner = checked::load(&mut NativeReader(reader), expected_len, maximum_len, &expected_sha256)
        .map_err(native_error)?;
    Ok(AuthenticatedArtifact { inner })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    // SHA-256("abc"), a standard SHA-256 known-answer vector.
    const ABC_SHA256: [u8; 32] = [
        0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22,
        0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00,
        0x15, 0xad,
    ];

    #[test]
    fn authenticates_exact_private_copy() {
        let mut source = Cursor::new(b"abc");
        let artifact = authenticate_private_copy(&mut source, 3, 3, ABC_SHA256).unwrap();
        assert_eq!(artifact.bytes(), b"abc");
        assert_eq!(artifact.len(), 3);
        assert!(!artifact.is_empty());
        assert_eq!(artifact.digest(), ABC_SHA256);
        assert_eq!(
            format!("{artifact:?}"),
            "AuthenticatedArtifact { len: 3, .. }"
        );
    }

    #[test]
    fn rejects_wrong_digest_and_mutated_source_contents() {
        let mut wrong_digest = ABC_SHA256;
        wrong_digest[31] ^= 1;
        assert!(matches!(
            authenticate_private_copy(&mut Cursor::new(b"abc"), 3, 3, wrong_digest),
            Err(ArtifactError::DigestMismatch)
        ));
        assert!(matches!(
            authenticate_private_copy(&mut Cursor::new(b"abd"), 3, 3, ABC_SHA256),
            Err(ArtifactError::DigestMismatch)
        ));
    }

    #[test]
    fn rejects_short_and_extra_data() {
        assert!(matches!(
            authenticate_private_copy(&mut Cursor::new(b"ab"), 3, 3, ABC_SHA256),
            Err(ArtifactError::Truncated)
        ));
        let mut extra = Cursor::new(b"abcd-and-more");
        assert!(matches!(
            authenticate_private_copy(&mut extra, 3, 3, ABC_SHA256),
            Err(ArtifactError::TrailingBytes)
        ));
        assert_eq!(extra.position(), 4, "trailing probe reads at most one byte");
    }

    #[test]
    fn invalid_lengths_do_not_read() {
        struct MustNotRead;
        impl Read for MustNotRead {
            fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                panic!("invalid lengths must be rejected before any read")
            }
        }
        assert!(matches!(
            authenticate_private_copy(&mut MustNotRead, 0, 3, ABC_SHA256),
            Err(ArtifactError::Empty)
        ));
        assert!(matches!(
            authenticate_private_copy(&mut MustNotRead, 4, 3, ABC_SHA256),
            Err(ArtifactError::TooLarge {
                expected: 4,
                maximum: 3
            })
        ));
        assert!(matches!(
            authenticate_private_copy(&mut MustNotRead, usize::MAX, usize::MAX, ABC_SHA256),
            Err(ArtifactError::TooLarge { .. })
        ));
    }

    #[test]
    fn later_host_mutation_does_not_change_authenticated_copy() {
        let mut source = Cursor::new(b"abc".to_vec());
        let artifact = authenticate_private_copy(&mut source, 3, 3, ABC_SHA256).unwrap();
        source.get_mut().fill(b'x');
        assert_eq!(source.get_ref(), b"xxx");
        assert_eq!(artifact.bytes(), b"abc");
        assert_eq!(artifact.digest(), ABC_SHA256);
    }

    #[test]
    fn errors_do_not_retain_host_error_text() {
        struct FailingReader;
        impl Read for FailingReader {
            fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                Err(io::Error::new(io::ErrorKind::Other, "host-provided text"))
            }
        }
        let error = authenticate_private_copy(&mut FailingReader, 3, 3, ABC_SHA256).unwrap_err();
        assert_eq!(error, ArtifactError::ReadFailed(io::ErrorKind::Other));
        assert!(!format!("{error:?}: {error}").contains("host-provided text"));
    }

    #[test]
    fn retries_interrupted_trailing_probe_but_rejects_other_errors() {
        struct ProbeReader {
            bytes: Cursor<&'static [u8]>,
            interrupted: bool,
            fail_probe: bool,
        }
        impl Read for ProbeReader {
            fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
                if self.bytes.position() < self.bytes.get_ref().len() as u64 {
                    return self.bytes.read(buffer);
                }
                assert_eq!(buffer.len(), 1);
                if !self.interrupted {
                    self.interrupted = true;
                    return Err(io::ErrorKind::Interrupted.into());
                }
                if self.fail_probe {
                    Err(io::ErrorKind::PermissionDenied.into())
                } else {
                    Ok(0)
                }
            }
        }
        let make_reader = |fail_probe| ProbeReader {
            bytes: Cursor::new(b"abc"),
            interrupted: false,
            fail_probe,
        };
        assert!(authenticate_private_copy(&mut make_reader(false), 3, 3, ABC_SHA256).is_ok());
        assert!(matches!(
            authenticate_private_copy(&mut make_reader(true), 3, 3, ABC_SHA256),
            Err(ArtifactError::ReadFailed(io::ErrorKind::PermissionDenied))
        ));
    }
}
