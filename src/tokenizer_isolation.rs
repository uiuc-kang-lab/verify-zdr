//! History independence for the actual public tokenizer entries.
//!
//! Same current input, immutable tables, and public buffer capacities determine
//! the same returned result and entire output buffer, regardless of prior
//! output/scratch contents. This is functional provenance; it says nothing
//! about timing, allocation by callers, physical erasure, or HF equivalence.
use vstd::prelude::*;
use super::{TokenizerError, encode, decode, format_chat};
use super::verified_core::{zero_words,zero_bytes};

verus! {
broadcast use vstd::seq_lib::group_seq_properties;

proof fn equal_word_output(a: Seq<u32>, b: Seq<u32>, n: int)
    requires a.len()==b.len(), 0<=n<=a.len(), a.take(n)==b.take(n),
        zero_words(a.skip(n)),zero_words(b.skip(n)),
    ensures a==b,
{
    assert forall|i:int| 0<=i<a.len() implies a[i]==b[i] by {
        if i<n { assert(a.take(n)[i]==a[i]); assert(b.take(n)[i]==b[i]); } else { assert(a.skip(n)[i-n]==0); assert(b.skip(n)[i-n]==0); }
    }
    assert(a =~= b);
}

proof fn equal_byte_output(a: Seq<u8>, b: Seq<u8>, n: int)
    requires a.len()==b.len(), 0<=n<=a.len(), a.take(n)==b.take(n),
        zero_bytes(a.skip(n)),zero_bytes(b.skip(n)),
    ensures a==b,
{
    assert forall|i:int| 0<=i<a.len() implies a[i]==b[i] by {
        if i<n { assert(a.take(n)[i]==a[i]); assert(b.take(n)[i]==b[i]); } else { assert(a.skip(n)[i-n]==0); assert(b.skip(n)[i-n]==0); }
    }
    assert(a =~= b);
}

pub fn encode_history_independent(text: &str,
    a: &mut[u32], b: &mut[u32], sa: &mut[u32], sb: &mut[u32],
    na: &mut[u8], nb: &mut[u8]) -> (result: (Result<usize,TokenizerError>,Result<usize,TokenizerError>))
    requires old(a).len()==old(b).len(), old(sa).len()==old(sb).len(), old(na).len()==old(nb).len(),
    ensures result.0==result.1, final(a)@==final(b)@,
        zero_words(final(sa)@),zero_words(final(sb)@),zero_bytes(final(na)@),zero_bytes(final(nb)@),
{
    let ra=encode(text,a,sa,na);
    let rb=encode(text,b,sb,nb);
    proof {
        match ra {
            Ok(n) => {
                assert(rb is Ok);
                assert(a@.take(n as int).len()==n);
                assert(b@.take(rb->Ok_0 as int).len()==rb->Ok_0);
                assert(rb->Ok_0==n);
                equal_word_output(a@,b@,n as int);
            },
            Err(_) => {
                assert(rb==ra);
                assert(a@.take(0) =~= b@.take(0));
                equal_word_output(a@,b@,0);
            },
        }
    }
    (ra,rb)
}

pub fn decode_history_independent(tokens: &[u32],skip_special: bool,a: &mut[u8],b: &mut[u8])
    -> (result: (Result<usize,TokenizerError>,Result<usize,TokenizerError>))
    requires old(a).len()==old(b).len(),
    ensures result.0==result.1,final(a)@==final(b)@,
{
    let ra=decode(tokens,a,skip_special);
    let rb=decode(tokens,b,skip_special);
    proof {
        match ra {
            Ok(n) => {
                assert(rb is Ok); assert(a@.take(n as int).len()==n);
                assert(b@.take(rb->Ok_0 as int).len()==rb->Ok_0);
                assert(rb->Ok_0==n);
                equal_byte_output(a@,b@,n as int);
            },
            Err(_) => {
                assert(rb==ra); assert(a@.take(0) =~= b@.take(0));
                equal_byte_output(a@,b@,0);
            },
        }
    }
    (ra,rb)
}

pub fn format_history_independent(system: Option<&str>,user: &str,a: &mut[u8],b: &mut[u8])
    -> (result: (Result<usize,TokenizerError>,Result<usize,TokenizerError>))
    requires old(a).len()==old(b).len(),
    ensures result.0==result.1,final(a)@==final(b)@,
{
    let ra=format_chat(system,user,a);
    let rb=format_chat(system,user,b);
    proof {
        match ra {
            Ok(n) => {
                assert(rb is Ok); assert(a@.take(n as int).len()==n);
                assert(b@.take(rb->Ok_0 as int).len()==rb->Ok_0);
                assert(rb->Ok_0==n);
                equal_byte_output(a@,b@,n as int);
            },
            Err(_) => {
                assert(rb==ra); assert(a@.take(0) =~= b@.take(0));
                equal_byte_output(a@,b@,0);
            },
        }
    }
    (ra,rb)
}
}
