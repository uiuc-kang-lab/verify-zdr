// Exercise the two actual cursor endpoints with archived response and receipt bytes.
use crate::boundary::{effects::Io, fixed_read};
use vstd::prelude::Seq;
#[path = "contiguous_receipt.rs"]
mod contiguous_receipt;

struct Cursor<'a> {
    response: &'a [u8],
    receipt: &'a [u8],
    limit: usize,
    write_ok: bool,
    flush_ok: bool,
    writes: usize,
    flushes: usize,
}
impl Io for Cursor<'_> {
    fn observed(&self) -> Seq<u8> { unreachable!() }
    fn received(&self) -> Seq<u8> { unreachable!() }
    fn read_exact(&mut self, bytes: &mut [u8]) -> bool {
        assert_eq!(bytes.len(), self.response.len());
        bytes[..self.limit].copy_from_slice(&self.response[..self.limit]);
        self.limit == bytes.len()
    }
    fn write_all(&mut self, bytes: &[u8]) -> bool {
        assert_eq!(bytes, self.receipt);
        self.writes += self.limit;
        self.write_ok
    }
    fn flush(&mut self) -> bool {
        self.flushes += 1;
        self.flush_ok
    }
}

pub fn check(archive: &[u8]) -> bool {
    let mut rest = archive;
    let mut frames = Vec::new();
    while !rest.is_empty() {
        let n = u32::from_be_bytes(rest[..4].try_into().unwrap()) as usize;
        frames.push(&rest[..4+n]);
        rest = &rest[4+n..];
    }
    if frames.len() == 4 { return false; }
    assert_eq!(frames.len(), 7);
    let (response, receipt) = (frames[5], frames[6]);
    assert_eq!((response.len(), receipt.len()), (50, 36));
    let digest = receipt[4..].try_into().unwrap();
    let mut io = Cursor { response, receipt, limit: 0, write_ok: false, flush_ok: false, writes: 0, flushes: 0 };
    for n in 0..=response.len() {
        io.limit = n;
        let mut data = [0xaa; 50];
        assert_eq!(fixed_read::read(&mut io, &mut data), n == response.len());
        assert_eq!(data[..n], response[..n]);
        assert!(data[n..].iter().all(|&v| v == 0xaa));
    }
    for n in 0..=receipt.len() {
        io.limit = n;
        io.writes = 0;
        assert!(!contiguous_receipt::send(&mut io, digest));
        assert_eq!((io.writes, io.flushes), (n, 0));
    }
    io.write_ok = true;
    for flush in [false, true] {
        io.flush_ok = flush;
        io.writes = 0;
        io.flushes = 0;
        assert_eq!(contiguous_receipt::send(&mut io, digest), flush);
        assert_eq!((io.writes, io.flushes), (36, 1));
    }
    true
}
