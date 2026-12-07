use crate::chat_format_utf8::{accepted_template_is_utf8, format_bytes};
use crate::input_utf8_induction::{finish, head, reject};
use vstd::prelude::*;
use vstd::utf8::{partial_valid_utf8, valid_utf8};

verus! {

// At either physical return the machine has consumed a valid prefix. Its
// error return additionally establishes a bad/incomplete scalar at the cut.
pub open spec fn terminal(bytes: Seq<u8>, index: int) -> bool {
    0 <= index <= bytes.len() && partial_valid_utf8(bytes, index)
        && (index == bytes.len() || head(bytes[index..]) != 4)
}

pub proof fn classify(bytes: Seq<u8>, index: int)
    requires terminal(bytes, index),
    ensures (index == bytes.len()) == valid_utf8(bytes),
{
    if index == bytes.len() {
        finish(bytes);
    } else {
        reject(bytes,index);
    }
}

// first and second are the two native core terminal indices along the normal
// producer path. An invalid user returns before constructing the template.
pub proof fn producer_encode_cut(user: Seq<u8>, first: int, second: int)
    requires user.len() <= 16384,
        terminal(user, first),
        first == user.len() ==> terminal(format_bytes(None,user),second),
    ensures
        (first == user.len() && second == format_bytes(None,user).len()) == valid_utf8(user),
        first < user.len() ==> !valid_utf8(user),
        first == user.len() ==> valid_utf8(format_bytes(None,user))
            && second == format_bytes(None,user).len()
            && second == user.len() + 69 && second <= 16453 && second <= 32768,
{
    classify(user,first);
    if first == user.len() {
        accepted_template_is_utf8(None,user);
        classify(format_bytes(None,user),second);
    }
}

// The generic public chat ABI receives borrowed str arguments. For any such
// successful formatter call, a core UTF-8 rejection is unreachable.
pub proof fn public_template_encode_cut(system: Option<Seq<u8>>, user: Seq<u8>, second: int)
    requires valid_utf8(user),
        match system { Some(s)=>valid_utf8(s), None=>true },
        terminal(format_bytes(system,user),second),
    ensures second == format_bytes(system,user).len()
        && second == user.len() + match system { Some(s)=>s.len()+99, None=>69 },
{
    accepted_template_is_utf8(system,user);
    classify(format_bytes(system,user),second);
    match system { Some(_) => {}, None => {} }
}
}
