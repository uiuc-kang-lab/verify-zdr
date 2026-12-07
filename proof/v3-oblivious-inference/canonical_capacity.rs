// Enroll the decomposition budget for the actual bounded V3 user template.
use crate::tokenizer::verified_tables::DECOMPOSITIONS;
#[cfg(verus_keep_ghost)]
use crate::{tokenizer::{self as tok, verified_core::{single_search,word_value},
    verified_normalization as norm}, v3_prompt};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8;

verus! {
const fn word(data:&[u8], i:usize)->(value:u32)
    requires i < data.len()/4,
    ensures value == word_value(data@,i as int),
{
    let k=4*i;
    let b=[data[k],data[k+1],data[k+2],data[k+3]];
    assert(b@ =~= data@.subrange(k as int,k+4));
    u32::from_le_bytes(b)
}
}

include!("capacity_admission.rs");

verus! {
pub exec const ENROLLED_CAPACITY: bool
    ensures ENROLLED_CAPACITY == (decomposition_rows() && ascii_template()),
{
    check_decompositions() && check_ascii_template()
}

pub proof fn admitted(user:Seq<u8>)
    requires decomposition_rows(), ascii_template(), utf8::valid_utf8(user), user.len()<=64,
    ensures utf8::valid_utf8(tok::format_bytes(None,user)),
        norm::decompose_from(utf8::decode_utf8(tok::format_bytes(None,user)),Seq::empty(),165)
            matches Ok(parts) && parts.len()<=165,
{
    bounded_ordering(user,165);
}
}

#[cfg(not(verus_keep_ghost))]
const _: () = assert!(ENROLLED_CAPACITY);
