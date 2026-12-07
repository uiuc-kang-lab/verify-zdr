//! Checked byte-span parser for the supported definite-length Nitro COSE envelope.
//!
//! Parsing does not authenticate a signature or decode the signed document.
//! Returned fields borrow the exact original bytes, without type normalization.
use vstd::prelude::*;

verus! {

pub const MAX_DOCUMENT: usize = 16384;

pub open spec fn be(bytes: Seq<u8>, start: int, count: nat) -> int
    decreases count,
{
    if count == 0 { 0 }
    else { be(bytes, start, (count - 1) as nat) * 256 + bytes[start + count - 1] as int }
}

pub open spec fn width(additional: int) -> int {
    if additional == 24 { 1 } else if additional == 25 { 2 }
    else if additional == 26 { 4 } else if additional == 27 { 8 } else { 0 }
}

proof fn be_prefix(bytes: Seq<u8>, start: int, short: nat, long: nat)
    requires 0 <= start, short <= long, start + long <= bytes.len(),
    ensures 0 <= be(bytes, start, short) <= be(bytes, start, long),
    decreases long,
{
    if long > 0 {
        be_prefix(bytes, start, 0, (long - 1) as nat);
        if short < long {
            be_prefix(bytes, start, short, (long - 1) as nat);
        }
    }
}

/// Exact CBOR major type and argument. All definite argument widths are
/// accepted, including non-minimal widths; reserved/indefinite forms are not.
pub open spec fn header(bytes: Seq<u8>, start: int, major: int, value: int, next: int) -> bool {
    &&& 0 <= start < next <= bytes.len()
    &&& bytes[start] as int / 32 == major
    &&& 0 <= value <= MAX_DOCUMENT
    &&& if bytes[start] as int % 32 < 24 {
        next == start + 1 && value == bytes[start] as int % 32
    } else {
        let w = width(bytes[start] as int % 32);
        w > 0 && next == start + 1 + w && value == be(bytes, start + 1, w as nat)
    }
}

struct Head { value: usize, next: usize }

fn read_head(bytes: &[u8], start: usize, major: u8) -> (head: Option<Head>)
    requires start <= bytes@.len(), major <= 7,
    ensures match head {
        Some(h) => header(bytes@, start as int, major as int, h.value as int, h.next as int),
        None => true,
    },
        forall|value: int, next: int| #[trigger] header(bytes@, start as int, major as int, value, next)
            ==> match head { Some(h) => h.value == value && h.next == next, None => false },
{
    if start == bytes.len() || bytes[start] / 32 != major { return None; }
    let additional = bytes[start] % 32;
    if additional < 24 {
        return Some(Head { value: additional as usize, next: start + 1 });
    }
    let count = if additional == 24 { 1usize } else if additional == 25 { 2usize }
        else if additional == 26 { 4usize } else if additional == 27 { 8usize }
        else { return None; };
    if bytes.len() - start - 1 < count { return None; }
    let mut value = 0usize;
    let mut i = 0usize;
    while i < count
        invariant
            i <= count <= 8,
            start < bytes@.len() <= usize::MAX,
            start as int + 1 + count <= bytes@.len(),
            bytes@[start as int] as int / 32 == major,
            additional == bytes@[start as int] as int % 32,
            count == width(additional as int),
            value <= MAX_DOCUMENT,
            value as int == be(bytes@, start as int + 1, i as nat),
        decreases count - i,
    {
        value = value * 256 + bytes[start + 1 + i] as usize;
        proof { be_prefix(bytes@, start as int + 1, (i + 1) as nat, count as nat); }
        if value > MAX_DOCUMENT { return None; }
        i += 1;
    }
    Some(Head { value, next: start + 1 + count })
}

pub struct Layout {
    pub array: usize,
    pub protected_head: usize,
    pub protected_start: usize,
    pub unprotected_head: usize,
    pub payload_head: usize,
    pub payload_start: usize,
    pub signature_head: usize,
    pub signature_start: usize,
}

pub struct Envelope<'a> {
    pub protected: &'a [u8],
    pub payload: &'a [u8],
    pub signature: &'a [u8],
    pub layout: Ghost<Layout>,
}

pub open spec fn valid_layout(bytes: Seq<u8>, l: Layout) -> bool {
    &&& 0 < bytes.len() <= MAX_DOCUMENT
    &&& (l.array == 0 || header(bytes, 0, 6, 18, l.array as int))
    &&& header(bytes, l.array as int, 4, 4, l.protected_head as int)
    &&& header(bytes, l.protected_head as int, 2, 4, l.protected_start as int)
    &&& l.unprotected_head == l.protected_start + 4
    &&& l.unprotected_head <= bytes.len()
    &&& bytes.subrange(l.protected_start as int, l.unprotected_head as int) == seq![0xa1u8, 1u8, 0x38u8, 0x22u8]
    &&& header(bytes, l.unprotected_head as int, 5, 0, l.payload_head as int)
    &&& header(bytes, l.payload_head as int, 2,
        l.signature_head as int - l.payload_start as int, l.payload_start as int)
    &&& l.payload_start < l.signature_head <= bytes.len()
    &&& bytes[l.payload_start as int] as int / 32 == 5
    &&& header(bytes, l.signature_head as int, 2, 96, l.signature_start as int)
    &&& l.signature_start + 96 == bytes.len()
}

pub open spec fn original_fields(bytes: Seq<u8>, envelope: Envelope) -> bool {
    let l = envelope.layout@;
    &&& valid_layout(bytes, l)
    &&& envelope.protected@ == bytes.subrange(l.protected_start as int, l.unprotected_head as int)
    &&& envelope.payload@ == bytes.subrange(l.payload_start as int, l.signature_head as int)
    &&& envelope.signature@ == bytes.subrange(l.signature_start as int, bytes.len() as int)
}

/// Success proves the exact four-element COSE envelope, optional tag 18,
/// ES384-only protected bytes, empty unprotected map, original field spans,
/// payload-map major type, 96-byte signature, and complete input consumption.
pub fn decode(bytes: &[u8]) -> (envelope: Option<Envelope<'_>>)
    ensures (envelope is Some) <==> (exists|l: Layout| valid_layout(bytes@, l)),
        match envelope {
        Some(e) => original_fields(bytes@, e),
        None => true,
    },
{
    let ghost witness = choose|l: Layout| valid_layout(bytes@, l);
    if bytes.len() == 0 || bytes.len() > MAX_DOCUMENT { return None; }
    let array = if bytes[0] / 32 == 6 {
        let tag = match read_head(bytes, 0, 6) { Some(h) => h, None => return None };
        if tag.value != 18 { return None; }
        tag.next
    } else { 0usize };
    let a = match read_head(bytes, array, 4) { Some(h) => h, None => return None };
    if a.value != 4 { return None; }
    let p = match read_head(bytes, a.next, 2) { Some(h) => h, None => return None };
    if p.value != 4 || bytes.len() - p.next < 4 { return None; }
    if bytes[p.next] != 0xa1 || bytes[p.next + 1] != 1
        || bytes[p.next + 2] != 0x38 || bytes[p.next + 3] != 0x22 { return None; }
    let u = match read_head(bytes, p.next + 4, 5) { Some(h) => h, None => return None };
    if u.value != 0 { return None; }
    let q = match read_head(bytes, u.next, 2) { Some(h) => h, None => return None };
    if q.value == 0 || q.value > bytes.len() - q.next { return None; }
    if bytes[q.next] / 32 != 5 { return None; }
    let s = match read_head(bytes, q.next + q.value, 2) { Some(h) => h, None => return None };
    if s.value != 96 || bytes.len() - s.next != 96 { return None; }
    proof {
        assert(bytes@.subrange(p.next as int, p.next as int + 4) =~= seq![0xa1u8, 1u8, 0x38u8, 0x22u8]);
        assert(valid_layout(bytes@, Layout { array, protected_head: a.next, protected_start: p.next,
            unprotected_head: (p.next + 4) as usize, payload_head: u.next, payload_start: q.next,
            signature_head: (q.next + q.value) as usize, signature_start: s.next }));
    }
    Some(Envelope {
        protected: &bytes[p.next..p.next + 4],
        payload: &bytes[q.next..q.next + q.value],
        signature: &bytes[s.next..],
        layout: Ghost(Layout { array, protected_head: a.next, protected_start: p.next,
            unprotected_head: (p.next + 4) as usize, payload_head: u.next, payload_start: q.next,
            signature_head: (q.next + q.value) as usize, signature_start: s.next }),
    })
}

/// Exact freshness window, with arithmetic in mathematical integers in the
/// specification. Invalid seconds-to-milliseconds conversion fails closed.
pub fn fresh_timestamp(timestamp: u64, now_seconds: u64) -> (ok: bool)
    ensures ok <==> (timestamp > 0 && now_seconds as int * 1000 <= u64::MAX
        && timestamp as int <= now_seconds as int * 1000 + 30000
        && now_seconds as int * 1000 <= timestamp as int + 300000),
{
    if timestamp == 0 || now_seconds > u64::MAX / 1000 { return false; }
    let now = now_seconds * 1000;
    if timestamp > now { timestamp - now <= 30000 }
    else { now - timestamp <= 300000 }
}
}
