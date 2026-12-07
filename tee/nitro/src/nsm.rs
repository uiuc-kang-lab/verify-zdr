//! NSM is the only server entropy source; there is no getrandom fallback.
use aws_nitro_enclaves_nsm_api::{
    api::{Request, Response},
    driver::{nsm_exit, nsm_init, nsm_process_request},
};
use confined_tee::{
    channel::{Error, EvidenceProvider},
    memory::clear_bytes,
    policy::Digest,
};
use snow::{
    params::{CipherChoice, DHChoice, HashChoice},
    resolvers::{CryptoResolver, DefaultResolver},
    types::{Cipher, Dh, Hash, Random},
};
use zeroize::Zeroize;
use confined_boundary::entropy;

pub struct Nsm {
    fd: i32,
    failed: bool,
}

fn reject(mut response: Response) -> Error {
    // Defensive only: GetRandom is not a valid DescribeNSM/Attestation reply.
    // Do not abandon a decoded entropy buffer on that unexpected branch.
    if let Response::GetRandom { random } = &mut response {
        random.zeroize();
    }
    Error::Evidence
}

impl Nsm {
    pub fn open() -> Result<Self, Error> {
        let fd = nsm_init();
        if fd < 0 {
            Err(Error::Evidence)
        } else {
            let device = Self { fd, failed: false };
            match nsm_process_request(fd, Request::DescribeNSM) {
                Response::DescribeNSM {
                    module_id,
                    digest: aws_nitro_enclaves_nsm_api::api::Digest::SHA384,
                    max_pcrs,
                    ..
                } if !module_id.is_empty() && max_pcrs >= 3 => Ok(device),
                response => Err(reject(response)),
            }
        }
    }
}
impl Nsm {
    /// Read the immutable boot measurements locally. Reject an unlocked,
    /// incorrectly sized or all-zero PCR, including a debug enclave.
    pub fn locked_boot_pcrs(&mut self) -> Result<[[u8; 48]; 3], Error> {
        let mut pcrs = [[0u8; 48]; 3];
        for (index, destination) in pcrs.iter_mut().enumerate() {
            match nsm_process_request(self.fd, Request::DescribePCR { index: index as u16 }) {
                Response::DescribePCR { lock: true, data } => {
                    *destination = data.as_slice().try_into().map_err(|_| Error::Evidence)?;
                    if *destination == [0; 48] { return Err(Error::Evidence); }
                }
                response => return Err(reject(response)),
            }
        }
        Ok(pcrs)
    }
}

impl Drop for Nsm {
    fn drop(&mut self) {
        nsm_exit(self.fd);
    }
}
impl EvidenceProvider for Nsm {
    fn evidence(&mut self, binding: Digest) -> Result<Vec<u8>, Error> {
        if self.failed {
            return Err(Error::Evidence);
        }
        match nsm_process_request(
            self.fd,
            Request::Attestation {
                user_data: Some(binding.to_vec().into()),
                nonce: None,
                public_key: None,
            },
        ) {
            Response::Attestation { document } => Ok(document),
            response => {
                self.failed = true;
                Err(reject(response))
            }
        }
    }
}
impl Random for Nsm {
    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), snow::Error> {
        let fd = self.fd;
        fill_random_guarded(dest, &mut self.failed, || nsm_process_request(fd, Request::GetRandom))
    }
}

struct EntropyChunk(Vec<u8>);
impl entropy::Chunk for EntropyChunk {
    fn bytes(&self) -> &[u8] { &self.0 }
}
struct EntropySource<F>(F);
impl<F: FnMut() -> Response> entropy::Source for EntropySource<F> {
    type Chunk = EntropyChunk;
    fn request(&mut self) -> Option<EntropyChunk> {
        match (self.0)() {
            Response::GetRandom { random } => Some(EntropyChunk(random)),
            _ => None,
        }
    }
    fn wipe_chunk(&mut self, chunk: &mut EntropyChunk) {
        // Keep the checked chunk's length stable while retaining Vec::zeroize's
        // full-capacity cleanup, including spare bytes from native decoding.
        clear_bytes(chunk.0.as_mut_slice());
        chunk.0.spare_capacity_mut().zeroize();
    }
    fn wipe_output(&mut self, output: &mut [u8]) { clear_bytes(output); }
}

fn fill_random_guarded(dest: &mut [u8], failed: &mut bool, request: impl FnMut() -> Response) -> Result<(), snow::Error> {
    if entropy::fill(&mut EntropySource(request), failed, dest) { Ok(()) } else { Err(snow::Error::Rng) }
}
#[cfg(test)]
fn fill_random(dest: &mut [u8], request: impl FnMut() -> Response) -> Result<(), snow::Error> {
    fill_random_guarded(dest, &mut false, request)
}
pub struct NsmResolver;
impl CryptoResolver for NsmResolver {
    fn resolve_rng(&self) -> Option<Box<dyn Random>> {
        Nsm::open().ok().map(|n| Box::new(n) as Box<dyn Random>)
    }
    fn resolve_dh(&self, c: &DHChoice) -> Option<Box<dyn Dh>> {
        DefaultResolver.resolve_dh(c)
    }
    fn resolve_hash(&self, c: &HashChoice) -> Option<Box<dyn Hash>> {
        DefaultResolver.resolve_hash(c)
    }
    fn resolve_cipher(&self, c: &CipherChoice) -> Option<Box<dyn Cipher>> {
        DefaultResolver.resolve_cipher(c)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn entropy_failure_clears_all_output_including_previous_chunks() {
        let mut output = [0xff; 8];
        let mut replies = [
            Response::GetRandom {
                random: vec![1, 2, 3],
            },
            Response::Error(aws_nitro_enclaves_nsm_api::api::ErrorCode::InternalError),
        ]
        .into_iter();
        assert!(fill_random(&mut output, || replies.next().unwrap()).is_err());
        assert_eq!(output, [0; 8]);
    }

    #[test]
    fn empty_entropy_fails_instead_of_retrying_forever() {
        let mut output = [0xff; 8];
        let mut calls = 0;
        assert!(fill_random(&mut output, || {
            calls += 1;
            assert_eq!(calls, 1);
            Response::GetRandom { random: vec![] }
        })
        .is_err());
        assert_eq!(output, [0; 8]);
    }

    #[test]
    fn entropy_chunks_are_copied_exactly_to_the_requested_bound() {
        let mut output = [0; 5];
        let mut replies = [
            Response::GetRandom { random: vec![1, 2] },
            Response::GetRandom {
                random: vec![3, 4, 5, 6],
            },
        ]
        .into_iter();
        assert!(fill_random(&mut output, || replies.next().unwrap()).is_ok());
        assert_eq!(output, [1, 2, 3, 4, 5]);
    }

    #[test]
    fn failure_permanently_disables_requests_and_clears_new_destinations() {
        let mut failed = false;
        let mut output = [0xff; 4];
        assert!(fill_random_guarded(&mut output, &mut failed, || {
            Response::Error(aws_nitro_enclaves_nsm_api::api::ErrorCode::InternalError)
        }).is_err());
        assert!(failed);
        assert_eq!(output, [0; 4]);
        output.fill(0xff);
        assert!(fill_random_guarded(&mut output, &mut failed, || {
            panic!("poisoned NSM must never request more entropy")
        }).is_err());
        assert_eq!(output, [0; 4]);
        assert!(fill_random_guarded(&mut [], &mut failed, || {
            panic!("even an empty request must respect poisoning")
        }).is_err());
    }
}
