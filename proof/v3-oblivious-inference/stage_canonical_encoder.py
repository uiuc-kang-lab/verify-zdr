"""Carry the optimized UTF-8 formatter contracts through public token preparation."""


def install(src, replace):
    encoder = src / "tokenizer_encode.rs"
    # Both normalization routes join the ordinary token loop in this profile.
    replace(encoder, "#[verifier::rlimit(20)]\nfn encode_inner", "#[verifier::rlimit(75)]\nfn encode_inner")
    source = encoder.read_text()
    start = source.index("pub fn encode(text: &str,")
    contract = source[source.index("    ensures ", start):source.index("\n{", start)]
    selected = """fn encode_selected(text: EncoderInput, output: &mut [u32],
    scratch: &mut [u32], normalized: &mut [u8]) -> Result<usize,TokenizerError>"""
    template = """pub(crate) fn encode_template(view: formatted_template::Formatted, output: &mut [u32],
    scratch: &mut [u32], normalized: &mut [u8]) -> Result<usize,TokenizerError>"""
    for signature, input_bytes in [(selected, "text.spec_bytes()"), (template, "view.content()")]:
        replace(encoder, signature, signature.replace("-> Result<usize,TokenizerError>",
                "-> (result: Result<usize,TokenizerError>)") + "\n" +
                contract.replace("text.spec_bytes()", input_bytes))

    original = """            if scratch.len()>=165 && normalized.len()==261 {
                return super::verified_normalization::encode_guarded(buffer,used,scratch,normalized,output);
            }
            super::verified_normalization::normalize_guarded(buffer,used,scratch,normalized)?"""
    replace(encoder, original, """            use super::verified_normalization::{capacity, ENROLLED_SCHEMA};
            if ENROLLED_SCHEMA && capacity::ENROLLED_CAPACITY {
                proof {capacity::admitted(view.user());}
                if scratch.len()>=165 && normalized.len()==261 {
                    return super::verified_normalization::encode_guarded(buffer,used,scratch,normalized,output);
                }
                super::verified_normalization::normalize_guarded(buffer,used,scratch,normalized)?
            } else {
                let s=utf8(&buffer[..used])?;
                normalize(s,scratch,normalized)?
            }""")

    prompt = src / "v3_prompt.rs"
    signature = """fn encode_view(view:tokenizer::verified_encode::formatted_template::Formatted,ids:&mut [u32;PREFILL_SLOTS])
    -> Result<usize,TokenizerError>"""
    replace(prompt, signature, signature.replace("-> Result<usize,TokenizerError>",
            "-> (result: Result<usize,TokenizerError>)") + """
    ensures match result {
        Ok(n) => n <= PREFILL_SLOTS && tokenizer::encode_model(view.content(), PREFILL_SLOTS as nat,
            PREFILL_SLOTS as nat, PREFILL_SLOTS as nat) == Ok(final(ids)@.take(n as int))
            && tokenizer::verified_core::zero_words(final(ids)@.skip(n as int)),
        Err(e) => tokenizer::encode_model(view.content(), PREFILL_SLOTS as nat, PREFILL_SLOTS as nat,
            PREFILL_SLOTS as nat) == Err(e) && tokenizer::verified_core::zero_words(final(ids)@),
    },""")
    replace(prompt, "if user.len() > INPUT_BYTES", "if user.as_bytes().len() > INPUT_BYTES")
