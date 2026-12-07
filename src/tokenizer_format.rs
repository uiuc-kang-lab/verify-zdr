//! Exact current-input template construction with checked ordinary-return cleanup.
use vstd::prelude::*;
use vstd::string::StringSliceAdditionalSpecFns;
use super::TokenizerError;
use super::verified_core::{append, clear_bytes};
#[cfg(verus_keep_ghost)]
use super::verified_core::zero_bytes;

verus! {
broadcast use vstd::seq_lib::group_seq_properties;

pub open spec fn format_bytes(system: Option<Seq<u8>>, user: Seq<u8>) -> Seq<u8> {
    (match system {
        Some(s) => b"<|im_start|>system\n"@ + s + b"<|im_end|>\n"@,
        None => Seq::empty(),
    }) + b"<|im_start|>user\n"@ + user
        + b"<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n"@
}

pub open spec fn system_bytes(system: Option<&str>) -> Option<Seq<u8>> {
    match system { Some(s) => Some(s.spec_bytes()), None => None }
}

pub open spec fn format_model(system: Option<Seq<u8>>, user: Seq<u8>, output_capacity: nat)
    -> Result<Seq<u8>, TokenizerError>
{
    let bytes = format_bytes(system, user);
    if bytes.len() <= output_capacity { Ok(bytes) }
    else { Err(TokenizerError::OutputTooSmall) }
}

fn format_inner(system: Option<&str>, user: &str, output: &mut [u8])
    -> (result: Result<usize, TokenizerError>)
    requires zero_bytes(old(output)@),
    ensures final(output).len() == old(output).len(),
        match result {
            Ok(n) => n <= final(output).len()
                && format_model(system_bytes(system), user.spec_bytes(), old(output).len() as nat)
                    == Ok(final(output)@.take(n as int))
                && zero_bytes(final(output)@.skip(n as int)),
            Err(e) => format_model(system_bytes(system), user.spec_bytes(), old(output).len() as nat) == Err(e),
        },
{
    let mut used = 0usize;
    if let Some(system) = system {
        append(output, &mut used, b"<|im_start|>system\n")?;
        append(output, &mut used, system.as_bytes())?;
        append(output, &mut used, b"<|im_end|>\n")?;
    }
    append(output, &mut used, b"<|im_start|>user\n")?;
    append(output, &mut used, user.as_bytes())?;
    append(output, &mut used, b"<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n")?;
    assert(output@.take(used as int) =~= format_bytes(system_bytes(system), user.spec_bytes()));
    assert(zero_bytes(output@.skip(used as int)));
    Ok(used)
}

/// Exact single-turn template. No escaping or input-role trust claim is made.
pub fn format_chat(system: Option<&str>, user: &str, output: &mut [u8])
    -> (result: Result<usize, TokenizerError>)
    ensures final(output).len() == old(output).len(),
        match result {
            Ok(n) => n <= final(output).len()
                && format_model(system_bytes(system), user.spec_bytes(), old(output).len() as nat)
                    == Ok(final(output)@.take(n as int))
                && zero_bytes(final(output)@.skip(n as int)),
            Err(e) => format_model(system_bytes(system), user.spec_bytes(), old(output).len() as nat) == Err(e)
                && zero_bytes(final(output)@),
        },
{
    clear_bytes(output);
    let result = format_inner(system, user, output);
    if result.is_err() { clear_bytes(output); }
    result
}

}
