//! Executable projection of an authenticated packet model's public length-prefixed frame.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use confined_boundary::{offer, packet_game};

verus! {
pub struct Projection {
    pub bytes: Vec<u8>,
    pub header: usize,
    pub body: usize,
    pub copied: usize,
}

pub fn project(c: &[u8], cut: usize) -> (p: Projection)
    requires c.len() <= u32::MAX, cut <= c.len() + 4,
    ensures
        p.bytes@ == packet_game::packet_frame(c@).take(cut as int),
        p.header == if cut < 4 {cut} else {4usize},
        p.body as int == cut - p.header,
        p.copied == cut,
{
    let n = c.len() as u32;
    let h = if cut < 4 { cut } else { 4 };
    // Restrict the only ciphertext slice supplied to the copy loop.
    let prefix = &c[..cut-h];
    let mut bytes = Vec::with_capacity(cut);
    let mut header = 0;
    let mut body = 0;
    let mut copied = 0;
    while header < h
        invariant
            header <= h, h <= 4, h <= cut,
            copied == header,
            bytes@ == offer::word_bytes(n).take(header as int),
        decreases h-header,
    {
        let b = match header {
            0 => (n >> 24) as u8,
            1 => (n >> 16) as u8,
            2 => (n >> 8) as u8,
            _ => n as u8,
        };
        bytes.push(b);
        assert(bytes@ =~= offer::word_bytes(n).take(header as int + 1));
        header += 1;
        copied += 1;
    }
    assert(bytes@ =~= packet_game::packet_frame(c@).take(h as int));
    while body < prefix.len()
        invariant
            header == h, h <= cut, prefix@ == c@.take((cut-h) as int),
            cut-h <= c.len(), c.len() <= u32::MAX,
            prefix.len() == cut-h, body <= prefix.len(), copied as int == h + body,
            h == 4 || prefix.len() == 0,
            bytes@ == packet_game::packet_frame(c@).take(copied as int),
            n == c.len() as u32,
        decreases prefix.len()-body,
    {
        assert(copied == 4 + body);
        assert(offer::word_bytes(n).len() == 4);
        assert(prefix@[body as int] == c@[body as int]);
        assert(packet_game::packet_frame(c@)[copied as int] == prefix@[body as int]);
        bytes.push(prefix[body]);
        assert(bytes@ =~= packet_game::packet_frame(c@).take(copied as int + 1));
        body += 1;
        copied += 1;
    }
    Projection { bytes, header, body, copied }
}
}
