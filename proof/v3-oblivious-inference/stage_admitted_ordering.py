"""Specialize ordering for callers with the verified canonical capacity contract."""
from pathlib import Path


def install(src, replace):
    ordered = src / "ordered_batch.rs"
    replace(ordered, "-> (result:Result<usize,TokenizerError>)", "-> (result:(usize,bool))")
    replace(ordered, """        &&& result == (if parts.len() > 165 || parts.len() > final(chars).len() {
            Err(TokenizerError::ScratchTooSmall)
        } else {Ok(parts.len() as usize)})""", """        &&& result.0 == if parts.len() <= 165 { parts.len() } else { 165nat }
        &&& result.1 == (parts.len() > 165)""")
    replace(ordered, "    if overflow || used > chars.len() { Err(TokenizerError::ScratchTooSmall) } else { Ok(used) }",
            "    (used, overflow)")
    replace(ordered, "    let result = fold_batch(&batch,chars);", """    let (used, overflow) = fold_batch(&batch,chars);
    let result = if overflow || used > chars.len() { Err(TokenizerError::ScratchTooSmall) } else { Ok(used) };""")
    with ordered.open("a") as dest:
        source = Path(__file__).with_name("admitted_ordering.rs").read_text()
        dest.write("\n" + source)
    replace(src / "tokenizer_normalization.rs",
            "let count=decomposition_batch::ordered_batch::formatted(template,used,chars)?;",
            "let count=decomposition_batch::ordered_batch::admitted(template,used,chars);")
    install_byte_capacity(src, replace)


def install_byte_capacity(src, replace):
    from stage_canonical_capacity import definitions

    capacity = src / "canonical_capacity.rs"
    replace(capacity, "use crate::tokenizer::verified_tables::DECOMPOSITIONS;",
            "use crate::tokenizer::verified_tables::{DECOMPOSITIONS,COMPOSITIONS};")
    replace(capacity, "single_search,word_value", "single_search,pair_search,word_value")
    names = ("fits_merge","composition_rows","check_compositions","matching_row","merge_width",
             "update_weight","composed_weight","encode_within_budget","composition_fits")
    with capacity.open("a") as dest:
        dest.write(definitions(names, {"check_compositions"}))
    replace(capacity, "(decomposition_rows() && ascii_template())",
            "(decomposition_rows() && ascii_template() && composition_rows())")
    replace(capacity, "check_decompositions() && check_ascii_template()",
            "(check_decompositions() && check_ascii_template() && check_compositions())")
    replace(capacity, "requires decomposition_rows(), ascii_template(),",
            "requires decomposition_rows(), ascii_template(), composition_rows(),")
    replace(capacity, "matches Ok(parts) && parts.len()<=165,",
            """matches Ok(parts) && parts.len()<=165 &&
                norm::encode_from(norm::compose_model(parts),0,Seq::empty(),261).is_ok(),""")
    replace(capacity, "    bounded_ordering(user,165);", """    bounded_ordering(user,165);
    let parts=norm::decompose_from(utf8::decode_utf8(tok::format_bytes(None,user)),Seq::empty(),165).unwrap();
    composition_fits(parts,261);""")
    norm = src / "tokenizer_normalization.rs"
    replace(norm, "old(chars).len() >= 165, old(bytes).len() == 261,",
            """encode_from(compose_model(decompose_from(vstd::utf8::decode_utf8(template@.take(used as int)),
            Seq::empty(),165).unwrap()),0,Seq::empty(),261).is_ok(),
        old(chars).len() >= 165, old(bytes).len() == 261,""")
    with (src / "fixed_normalized_bytes.rs").open("a") as dest:
        dest.write(Path(__file__).with_name("admitted_bytes.rs").read_text())
    emission = src / "byte_emission.rs"
    replace(emission, "requires count<=165<=old(chars).len(),", """requires
        encode_from(old(chars)@.take(count as int),0,Seq::empty(),261).is_ok(),
        count<=165<=old(chars).len(),""")
    replace(emission, """    let emission=fixed_normalized_bytes::bounded(chars,count,bytes);
    let len=match emission {Ok(n)=>n,Err(_)=>0};""",
            "    let len=fixed_normalized_bytes::admitted(chars,count,bytes);")
    replace(emission, "return match emission {Err(e)=>Err(e),Ok(_)=>Ok(n)};", "return Ok(n);")
    replace(emission, "    match emission {Err(e)=>Err(e),Ok(_)=>result}", "    result")
