//! Canonical bounded public offer encoding and parsing used by the channel.
use vstd::prelude::*;

verus! {
pub const HEADER: usize = 176;
pub const MAX_EVIDENCE: usize = 16384;
pub const MAX_APPLICATION: u32 = 61440;

pub struct Offer<'a> {
    pub key: [u8; 32],
    pub deployment: [[u8; 32]; 4],
    pub max_request: u32,
    pub max_response: u32,
    pub evidence: &'a [u8],
}

pub open spec fn word(bytes: Seq<u8>, start: int) -> int {
    bytes[start] as int * 16777216 + bytes[start + 1] as int * 65536
        + bytes[start + 2] as int * 256 + bytes[start + 3] as int
}

pub open spec fn word_bytes(value: u32) -> Seq<u8> {
    seq![((value >> 24) as u8), ((value >> 16) as u8), ((value >> 8) as u8), (value as u8)]
}

pub fn read_word(bytes: &[u8], start: usize) -> (n: u32)
    requires start as int + 4 <= bytes@.len(),
    ensures n as int == word(bytes@, start as int),
{
    (bytes[start] as u32) * 16777216 + (bytes[start + 1] as u32) * 65536
        + (bytes[start + 2] as u32) * 256 + bytes[start + 3] as u32
}

pub fn write_word(bytes: &mut [u8], start: usize, value: u32)
    requires start as int + 4 <= old(bytes)@.len(),
    ensures final(bytes)@.len() == old(bytes)@.len(),
        word(final(bytes)@, start as int) == value,
        final(bytes)@.subrange(start as int, start as int + 4) == word_bytes(value),
        forall|i: int| 0 <= i < old(bytes)@.len() && !(start <= i < start + 4)
            ==> #[trigger] final(bytes)@[i] == old(bytes)@[i],
{
    let a = (value >> 24) as u8;
    let b = (value >> 16) as u8;
    let c = (value >> 8) as u8;
    let d = value as u8;
    assert(((value >> 24) as u8) as u32 * 16777216
        + ((value >> 16) as u8) as u32 * 65536
        + ((value >> 8) as u8) as u32 * 256 + (value as u8) as u32 == value) by(bit_vector);
    bytes[start] = a;
    bytes[start + 1] = b;
    bytes[start + 2] = c;
    bytes[start + 3] = d;
}

pub fn digest(bytes: &[u8], start: usize) -> (out: [u8; 32])
    requires start as int + 32 <= bytes@.len(),
    ensures forall|i: int| 0 <= i < 32 ==> #[trigger] out@[i] == bytes@[start + i],
{
    let _length = bytes.len();
    let mut out = [0u8; 32];
    let mut i = 0usize;
    while i < 32
        invariant i <= 32, start as int + 32 <= bytes@.len(), bytes@.len() <= usize::MAX,
            forall|j: int| 0 <= j < i ==> #[trigger] out@[j] == bytes@[start + j],
        decreases 32 - i,
    {
        out[i] = bytes[start + i];
        i += 1;
    }
    out
}

pub open spec fn valid(bytes: Seq<u8>) -> bool {
    &&& HEADER <= bytes.len() <= HEADER + MAX_EVIDENCE
    &&& bytes[0] == 90 && bytes[1] == 84 && bytes[2] == 79 && bytes[3] == 49
    &&& 0 < word(bytes, 172) <= MAX_EVIDENCE
    &&& bytes.len() == HEADER + word(bytes, 172)
}

pub open spec fn matches_offer(bytes: Seq<u8>, offer: Offer) -> bool {
    &&& valid(bytes)
    &&& offer.key@ == bytes.subrange(4, 36)
    &&& offer.deployment@[0]@ == bytes.subrange(36, 68)
    &&& offer.deployment@[1]@ == bytes.subrange(68, 100)
    &&& offer.deployment@[2]@ == bytes.subrange(100, 132)
    &&& offer.deployment@[3]@ == bytes.subrange(132, 164)
    &&& offer.max_request == word(bytes, 164)
    &&& offer.max_response == word(bytes, 168)
    &&& offer.evidence@ == bytes.subrange(176, bytes.len() as int)
}

pub fn decode(bytes: &[u8]) -> (offer: Option<Offer<'_>>)
    ensures (offer is Some) <==> valid(bytes@),
        match offer { Some(o) => matches_offer(bytes@, o), None => true },
{
    if bytes.len() < HEADER || bytes.len() > HEADER + MAX_EVIDENCE
        || bytes[0] != 90 || bytes[1] != 84 || bytes[2] != 79 || bytes[3] != 49 {
        return None;
    }
    let evidence_len = read_word(bytes, 172) as usize;
    if evidence_len == 0 || evidence_len > MAX_EVIDENCE || bytes.len() != HEADER + evidence_len {
        return None;
    }
    let key = digest(bytes, 4);
    let executable = digest(bytes, 36);
    let model = digest(bytes, 68);
    let tokenizer = digest(bytes, 100);
    let configuration = digest(bytes, 132);
    proof {
        assert(key@ =~= bytes@.subrange(4, 36));
        assert(executable@ =~= bytes@.subrange(36, 68));
        assert(model@ =~= bytes@.subrange(68, 100));
        assert(tokenizer@ =~= bytes@.subrange(100, 132));
        assert(configuration@ =~= bytes@.subrange(132, 164));
    }
    Some(Offer {
        key, deployment: [executable, model, tokenizer, configuration],
        max_request: read_word(bytes, 164), max_response: read_word(bytes, 168),
        evidence: &bytes[HEADER..],
    })
}

pub fn encode(bytes: &mut [u8], offer: Offer) -> (ok: bool)
    ensures final(bytes)@.len() == old(bytes)@.len(),
        ok <==> (0 < offer.evidence@.len() <= MAX_EVIDENCE
            && old(bytes)@.len() == HEADER + offer.evidence@.len()),
        ok ==> matches_offer(final(bytes)@, offer),
        !ok ==> final(bytes)@ == old(bytes)@,
{
    if offer.evidence.len() == 0 || offer.evidence.len() > MAX_EVIDENCE
        || bytes.len() != HEADER + offer.evidence.len() { return false; }
    let _key_len = offer.key.len();
    let _executable_len = offer.deployment[0].len();
    let _model_len = offer.deployment[1].len();
    let _tokenizer_len = offer.deployment[2].len();
    let _configuration_len = offer.deployment[3].len();
    bytes[0] = 90; bytes[1] = 84; bytes[2] = 79; bytes[3] = 49;
    let mut i = 0usize;
    while i < 32
        invariant i <= 32, bytes@.len() == old(bytes)@.len(),
            offer.key@.len() == 32, offer.deployment@[0]@.len() == 32,
            offer.deployment@[1]@.len() == 32, offer.deployment@[2]@.len() == 32,
            offer.deployment@[3]@.len() == 32,
            bytes@.len() == HEADER + offer.evidence@.len(),
            bytes@[0] == 90, bytes@[1] == 84, bytes@[2] == 79, bytes@[3] == 49,
            forall|j: int| 0 <= j < i ==> #[trigger] bytes@[4 + j] == offer.key@[j],
            forall|j: int| 0 <= j < i ==> #[trigger] bytes@[36 + j] == offer.deployment@[0]@[j],
            forall|j: int| 0 <= j < i ==> #[trigger] bytes@[68 + j] == offer.deployment@[1]@[j],
            forall|j: int| 0 <= j < i ==> #[trigger] bytes@[100 + j] == offer.deployment@[2]@[j],
            forall|j: int| 0 <= j < i ==> #[trigger] bytes@[132 + j] == offer.deployment@[3]@[j],
        decreases 32 - i,
    {
        bytes[4 + i] = offer.key[i];
        bytes[36 + i] = offer.deployment[0][i];
        bytes[68 + i] = offer.deployment[1][i];
        bytes[100 + i] = offer.deployment[2][i];
        bytes[132 + i] = offer.deployment[3][i];
        i += 1;
    }
    proof {
        assert forall|j: int| 0 <= j < 32 implies offer.key@[j] == bytes@.subrange(4, 36)[j] by {
            assert(bytes@[4 + j] == offer.key@[j]);
        }
        assert forall|j: int| 0 <= j < 32 implies offer.deployment@[0]@[j] == bytes@.subrange(36, 68)[j] by {
            assert(bytes@[36 + j] == offer.deployment@[0]@[j]);
        }
        assert forall|j: int| 0 <= j < 32 implies offer.deployment@[1]@[j] == bytes@.subrange(68, 100)[j] by {
            assert(bytes@[68 + j] == offer.deployment@[1]@[j]);
        }
        assert forall|j: int| 0 <= j < 32 implies offer.deployment@[2]@[j] == bytes@.subrange(100, 132)[j] by {
            assert(bytes@[100 + j] == offer.deployment@[2]@[j]);
        }
        assert forall|j: int| 0 <= j < 32 implies offer.deployment@[3]@[j] == bytes@.subrange(132, 164)[j] by {
            assert(bytes@[132 + j] == offer.deployment@[3]@[j]);
        }
        assert(offer.key@ =~= bytes@.subrange(4, 36));
        assert(offer.deployment@[0]@ =~= bytes@.subrange(36, 68));
        assert(offer.deployment@[1]@ =~= bytes@.subrange(68, 100));
        assert(offer.deployment@[2]@ =~= bytes@.subrange(100, 132));
        assert(offer.deployment@[3]@ =~= bytes@.subrange(132, 164));
    }
    write_word(bytes, 164, offer.max_request);
    write_word(bytes, 168, offer.max_response);
    write_word(bytes, 172, offer.evidence.len() as u32);
    let mut j = 0usize;
    while j < offer.evidence.len()
        invariant j <= offer.evidence@.len(),
            bytes@.len() == old(bytes)@.len(),
            bytes@.len() == HEADER + offer.evidence@.len(),
            valid(bytes@),
            offer.key@ == bytes@.subrange(4, 36),
            offer.deployment@[0]@ == bytes@.subrange(36, 68),
            offer.deployment@[1]@ == bytes@.subrange(68, 100),
            offer.deployment@[2]@ == bytes@.subrange(100, 132),
            offer.deployment@[3]@ == bytes@.subrange(132, 164),
            offer.max_request == word(bytes@, 164), offer.max_response == word(bytes@, 168),
            forall|k: int| 0 <= k < j ==> #[trigger] bytes@[HEADER + k] == offer.evidence@[k],
        decreases offer.evidence.len() - j,
    {
        bytes[HEADER + j] = offer.evidence[j];
        j += 1;
    }
    proof {
        assert forall|k: int| 0 <= k < offer.evidence@.len()
            implies offer.evidence@[k] == bytes@.subrange(176, bytes@.len() as int)[k] by {
            assert(bytes@[HEADER + k] == offer.evidence@[k]);
        }
        assert(offer.evidence@ =~= bytes@.subrange(176, bytes@.len() as int));
    }
    true
}

pub fn valid_limits(request: u32, response: u32) -> (ok: bool)
    ensures ok <==> (0 < request <= MAX_APPLICATION && 0 < response <= MAX_APPLICATION),
{ request > 0 && request <= MAX_APPLICATION && response > 0 && response <= MAX_APPLICATION }
/// Four network-order bytes uniquely encode their decoded 32-bit length.
pub proof fn canonical_word(header:Seq<u8>,value:u32)
    requires header.len()==4, word(header,0)==value as int,
    ensures header==word_bytes(value),
{
    let a=header[0];let b=header[1];let c=header[2];let d=header[3];
    let v=value;
    assert(((v>>24) as u8)==a && ((v>>16) as u8)==b && ((v>>8) as u8)==c && v as u8==d)
        by(bit_vector)
        requires v==(a as u32)*16777216u32+(b as u32)*65536u32+(c as u32)*256u32+d as u32;
    assert(header =~= word_bytes(value));
}

}
