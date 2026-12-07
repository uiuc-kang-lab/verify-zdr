//! Transfer a flat digest checked by positional reads to a different read
//! partition on the same retained immutable Linux checkpoint descriptor.
use vstd::prelude::*;

verus! {

pub enum Reply { Data(Seq<u8>), Eof, Error, Retry }
pub enum Phase { Reading, Done, Failed }
pub struct Pass { pub phase:Phase, pub bytes:Seq<u8> }
pub enum Mode { HashBySize, LoadToEof }

pub open spec fn start(mode:Mode,size:nat)->Pass {
    Pass {phase:if mode is HashBySize && size==0 {Phase::Done} else {Phase::Reading},
          bytes:Seq::empty()}
}
// Model one returned block. The Python loop completes exactly at its
// fstat size. A loader may issue another read to observe EOF. A successful
// Rust load using a known-size buffer can also be described by HashBySize.
pub open spec fn advance(s:Pass,r:Reply,mode:Mode,size:nat)->Pass {
    if !(s.phase is Reading) {s} else {
        match r {
            Reply::Retry => s,
            Reply::Error => Pass{phase:Phase::Failed,..s},
            Reply::Eof => Pass{
                phase:if mode is LoadToEof {Phase::Done} else {Phase::Failed},..s},
            Reply::Data(b) => {
                let n=s.bytes.len()+b.len();
                if b.len()==0 || n>size || (mode is HashBySize && b.len()>1048576) {
                    Pass {phase:Phase::Failed,..s}
                } else {
                    Pass {phase:if mode is HashBySize && n==size {Phase::Done} else {Phase::Reading},
                          bytes:s.bytes+b}
                }
            },
        }
    }
}

pub open spec fn pass(rows:Seq<Reply>,mode:Mode,size:nat)->Pass decreases rows.len() {
    if rows.len()==0 {start(mode,size)}
    else {advance(pass(rows.drop_last(),mode,size),rows.last(),mode,size)}
}

// Linux premise: each successful read aliases the same immutable inode
// contents at its actual byte cursor. The two passes may run on different
// schedules, observe short reads/errors, and stop at different points.
// Only reached operations in a live pass need a read correspondence.
pub open spec fn faithful(image:Seq<u8>,rows:Seq<Reply>,mode:Mode)->bool decreases rows.len() {
    if rows.len()==0 {true} else {
        let prefix=rows.drop_last();
        let s=pass(prefix,mode,image.len());
        faithful(image,prefix,mode) && (s.phase is Reading ==> match rows.last() {
            Reply::Data(b) => s.bytes.len()+b.len()<=image.len() &&
                b==image.subrange(s.bytes.len() as int,(s.bytes.len()+b.len()) as int),
            Reply::Eof => s.bytes.len()==image.len(),
            _ => true,
        })
    }
}

pub proof fn exact_prefix(image:Seq<u8>,rows:Seq<Reply>,mode:Mode)
    requires faithful(image,rows,mode),
    ensures ({
        let s=pass(rows,mode,image.len());
        &&& s.bytes.is_prefix_of(image)
        &&& s.phase is Done ==> s.bytes==image
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let prev=rows.drop_last();
        exact_prefix(image,prev,mode);
        let s=pass(prev,mode,image.len());
        if s.phase is Reading {
            if let Reply::Data(b)=rows.last() {
                let end=(s.bytes.len()+b.len()) as int;
                assert(s.bytes+b =~= image.take(end));
            }
        }
    }
}

pub proof fn checked_decoder_image<D>(image:Seq<u8>,enrolled:Seq<u8>,
    hash_rows:Seq<Reply>,load_rows:Seq<Reply>,load_mode:Mode,sha:spec_fn(Seq<u8>)->D)
    requires faithful(image,hash_rows,Mode::HashBySize), faithful(image,load_rows,load_mode),
        pass(hash_rows,Mode::HashBySize,image.len()).phase is Done,
        pass(load_rows,load_mode,image.len()).phase is Done,
        sha(pass(hash_rows,Mode::HashBySize,image.len()).bytes)==sha(enrolled),
    ensures ({
        let decoder=pass(load_rows,load_mode,image.len()).bytes;
        &&& decoder==pass(hash_rows,Mode::HashBySize,image.len()).bytes
        &&& decoder!=enrolled ==> image!=enrolled && sha(image)==sha(enrolled)
    }),
{
    exact_prefix(image,hash_rows,Mode::HashBySize);
    exact_prefix(image,load_rows,load_mode);
}
}
