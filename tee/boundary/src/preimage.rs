//! Exact domain-separated SHA-256 preimages; hashing itself is a crypto premise.
use vstd::prelude::*;
use crate::offer::write_word;

verus! {
pub const NOISE: &[u8; 32] = b"Noise_NK_25519_ChaChaPoly_SHA256";
pub const DEPLOYMENT: &[u8; 31] = b"zdr-tee/deployment-identity/v1\0";
pub const CONFIGURATION: &[u8; 59] = b"confined-tee/config/v1\0one-request\0no-resume\0no-early-data\0";
pub const BINDING: &[u8; 33] = b"confined-tee/attested-channel/v1\0";

pub fn copy_at(destination: &mut [u8], start: usize, source: &[u8])
    requires start as int + source@.len() <= old(destination)@.len(),
    ensures final(destination)@.len() == old(destination)@.len(),
        final(destination)@.subrange(start as int, start as int + source@.len()) == source@,
        forall|i: int| 0 <= i < old(destination)@.len()
            && !(start <= i < start + source@.len())
            ==> #[trigger] final(destination)@[i] == old(destination)@[i],
{
    let _length = destination.len();
    let mut i = 0usize;
    while i < source.len()
        invariant i <= source@.len(), start as int + source@.len() <= destination@.len(),
            destination@.len() == old(destination)@.len(), destination@.len() <= usize::MAX,
            forall|j: int| 0 <= j < i ==> #[trigger] destination@[start + j] == source@[j],
            forall|j: int| 0 <= j < old(destination)@.len() && !(start <= j < start + source@.len())
                ==> #[trigger] destination@[j] == old(destination)@[j],
        decreases source.len() - i,
    { destination[start + i] = source[i]; i += 1; }
    proof {
        assert forall|j: int| 0 <= j < source@.len()
            implies source@[j] == destination@.subrange(start as int, start as int + source@.len())[j] by {
            assert(destination@[start + j] == source@[j]);
        }
        assert(destination@.subrange(start as int, start as int + source@.len()) =~= source@);
    }
}

pub open spec fn deployment_input(fields: &[[u8; 32]; 4]) -> Seq<u8> {
    DEPLOYMENT@ + fields@[0]@ + fields@[1]@ + fields@[2]@ + fields@[3]@
}
pub open spec fn configuration_input(request: u32, response: u32) -> Seq<u8> {
    CONFIGURATION@ + NOISE@ + crate::offer::word_bytes(request) + crate::offer::word_bytes(response)
}
pub open spec fn binding_input(nonce: &[u8; 32], key: &[u8; 32], deployment: &[u8; 32]) -> Seq<u8> {
    BINDING@ + NOISE@ + nonce@ + key@ + deployment@
}

pub fn deployment(fields: &[[u8; 32]; 4]) -> (out: [u8; 159])
    ensures out@ == deployment_input(fields),
{
    let mut out = [0u8; 159];
    copy_at(&mut out[..], 0, DEPLOYMENT);
    copy_at(&mut out[..], 31, &fields[0]);
    copy_at(&mut out[..], 63, &fields[1]);
    copy_at(&mut out[..], 95, &fields[2]);
    copy_at(&mut out[..], 127, &fields[3]);
    proof { assert(out@ =~= deployment_input(fields)); }
    out
}

pub fn configuration(request: u32, response: u32) -> (out: [u8; 99])
    ensures out@ == configuration_input(request, response),
{
    let mut out = [0u8; 99];
    copy_at(&mut out[..], 0, CONFIGURATION);
    copy_at(&mut out[..], 59, NOISE);
    write_word(&mut out[..], 91, request);
    write_word(&mut out[..], 95, response);
    proof { assert(out@ =~= configuration_input(request, response)); }
    out
}

pub fn binding(nonce: &[u8; 32], key: &[u8; 32], deployment: &[u8; 32]) -> (out: [u8; 161])
    ensures out@ == binding_input(nonce, key, deployment),
{
    let mut out = [0u8; 161];
    copy_at(&mut out[..], 0, BINDING);
    copy_at(&mut out[..], 33, NOISE);
    copy_at(&mut out[..], 65, nonce);
    copy_at(&mut out[..], 97, key);
    copy_at(&mut out[..], 129, deployment);
    proof { assert(out@ =~= binding_input(nonce, key, deployment)); }
    out
}
}
