"""Combine the genuine and prepared dispatcher client overlays after authentication."""
import argparse
from pathlib import Path
import re
import runpy
import shutil


def align_tokenizer_tables(dest):
    path = dest / "src/tokenizer_tables.rs"
    text = path.read_text()
    text = text.replace("verus! {", """verus! {

#[repr(C, align(4096))]
pub struct AlignedTable<const N: usize>(pub [u8; N]);""", 1)
    text, count = re.subn(r'= (include_bytes!\("\.\./models/tokenizer/\w+\.bin"\));',
                          r'= &AlignedTable(*\1).0;', text)
    if count != 10:
        raise ValueError("unexpected tokenizer table definitions")
    path.write_text(text)


def contiguous_request(dest, replace):
    client = dest / "tee/boundary/src/client.rs"
    seal = "                &&& final(wire)@.skip(4)==P::seal_model(self.transport().send_key()"
    replace(client, seal, "                &&& final(wire)@==padded_effects::frame(final(wire)@.skip(4))\n" + seal)
    shutil.copyfile(Path(__file__).with_name("contiguous_request.rs"), client.with_name("contiguous_request.rs"))
    with client.open("a") as output:
        output.write('\ninclude!("contiguous_request.rs");\n')
    replace(dest / "tee/nitro/src/protocol.rs", """    let pending=established.padded_send(&[0;8],body,original.as_mut_slice(),send_scratch.as_mut_slice(),
        &mut request_wire).ok_or_else(||effect_failed(effects::Error::Protocol))?;
    let mut io=Checked::new(StreamIo(stream));
    effects::write_frame(&mut io,&request_wire[4..],q+29).map_err(effect_failed)?;""",
            """    let mut io=Checked::new(StreamIo(stream));
    let pending=established.send_framed_request(&mut io,&[0;8],body,original.as_mut_slice(),
        send_scratch.as_mut_slice(),&mut request_wire).map_err(effect_failed)?;""")


def install_decomposition_scan(dest, verified=False):
    src = dest / "src"
    source = "verified_decomposition_scan.rs" if verified else "decomposition_scan.rs"
    shutil.copyfile(Path(__file__).with_name(source), src / "decomposition_scan.rs")
    normalization = src / "tokenizer_normalization.rs"
    text = normalization.read_text()
    if verified:
        marker = "fn decomposition(cp:"
        original = text.index(marker)
        body = text.index("\n{\n", original) + len("\n{\n")
        text = text[:body] + """    if ENROLLED_SCHEMA {
        return Ok(decomposition_scan::scan(DECOMPOSITIONS, cp, parts));
    }
""" + text[body:]
        text = text[:original] + """pub(super) exec const ENROLLED_SCHEMA: bool
    ensures ENROLLED_SCHEMA == decomposition_scan::schema(DECOMPOSITIONS@),
{
    decomposition_scan::check_schema(DECOMPOSITIONS)
}

""" + text[original:]
        text = text.replace('use vstd::prelude::*;', '#[path = "decomposition_scan.rs"] mod decomposition_scan;\nuse vstd::prelude::*;', 1)
        normalization.write_text(text + "\n#[cfg(not(verus_keep_ghost))] const _: () = assert!(ENROLLED_SCHEMA);\n")
        return
    start = text.index("fn decomposition(cp:")
    end = text.index("#[verifier::opaque]", start)
    normalization.write_text(text[:start].replace('use vstd::prelude::*;',
        '#[path = "decomposition_scan.rs"] mod decomposition_scan;\nuse vstd::prelude::*;', 1) + """fn decomposition(cp: u32, parts: &mut [u32; 4]) -> Result<usize, TokenizerError> {
    Ok(decomposition_scan::scan(DECOMPOSITIONS, cp, parts))
}

""" + text[end:])


def install_canonical_batch(src, replace):
    # The submodule keeps its original destructor. Its storage, consumers and
    # checked routines are defined together only in the opt-in profile.
    batch = src / "decomposition_batch.rs"
    replace(src / "tokenizer_normalization.rs", "let decomposed = if text.len() <=",
            "let decomposed = if text.as_bytes().len() <=")
    before_types, tail = batch.read_text().split("#[derive(Clone, Copy)]")
    _, drop_and_routines = tail.split("impl Drop for Batch")
    destructor, _ = drop_and_routines.split("#[inline(never)]\nfn scan_all(")
    batch.write_text(before_types + '#[path = "ordered_batch.rs"] pub(super) mod ordered_batch;\n'
                     + 'include!("canonical_batch.rs");\n\nimpl Drop for Batch' + destructor
                     + 'include!("verified_bounded_batch.rs");\n')
    for source, target in (("canonical_batch.rs", "canonical_batch.rs"),
                           ("verified_bounded_batch.rs", "verified_bounded_batch.rs"),
                           ("verified_ordered_batch.rs", "ordered_batch.rs")):
        shutil.copyfile(Path(__file__).with_name(source), src / target)
    for helper in ("stage_formatted_invariant.py", "stage_guarded_contracts.py", "stage_canonical_encoder.py"):
        runpy.run_path(str(Path(__file__).with_name(helper)))["install"](src, replace)
    runpy.run_path(str(Path(__file__).with_name("stage_canonical_capacity.py")))["install"](src)


def install_byte_slots(src, replace):
    batch = src / "decomposition_batch.rs"
    shutil.copyfile(Path(__file__).with_name("byte_slots.rs"), src / "byte_slots.rs")
    replace(batch, "use super::{", '#[path = "byte_slots.rs"] mod byte_slots;\nuse super::{')
    replace(batch, "pub(super) fn bounded", """#[inline(never)]
fn pack(bytes: &[u8; TEMPLATE_BYTES + 3], used: usize, batch: &mut Batch) {
    for (i, slot) in batch.0.iter_mut().enumerate() {
        slot.scalar = byte_slots::scalar([bytes[i], bytes[i+1], bytes[i+2], bytes[i+3]], i < used);
    }
}

pub(super) fn bounded""")
    replace(batch, """    let mut count = 0;
    for scalar in text.chars() {
        let slot = batch.0.get_mut(count).ok_or(TokenizerError::ScratchTooSmall)?;
        slot.scalar = scalar as u32;
        count += 1;
    }""", """    let mut bytes = [0u8; TEMPLATE_BYTES + 3];
    bytes[..text.len()].copy_from_slice(text.as_bytes());
    pack(&bytes, text.len(), &mut batch);
    bytes.fill(0);
    core::hint::black_box(&bytes);""")
    replace(batch, "for slot in &batch.0[..count] {", """for slot in &batch.0 {
        if slot.scalar == byte_slots::INACTIVE { continue; }""")


def borrow_template(src, replace):
    batch = src / "decomposition_batch.rs"
    replace(batch, "    let mut batch = Batch([EMPTY; TEMPLATE_BYTES]);\n    let mut bytes", "    let mut bytes")
    replace(batch, "    pack(&bytes, text.len(), &mut batch);", "    let result = guarded(&bytes, text.len(), chars);")
    replace(batch, "    scan_all(&mut batch);", """    result
}

#[inline(never)]
pub(super) fn guarded(bytes: &[u8; TEMPLATE_BYTES + 3], used: usize, chars: &mut [u32])
    -> Result<usize, TokenizerError>
{
    let mut batch = Batch([EMPTY; TEMPLATE_BYTES]);
    pack(bytes, used, &mut batch);
    scan_all(&mut batch);""")
    normalization = src / "tokenizer_normalization.rs"
    marker = "pub fn normalize(text:"
    replace(normalization, marker, """#[cfg(feature = "v3-oblivious")]
pub(super) fn normalize_guarded(template: &[u8; 136], used: usize, chars: &mut [u32], bytes: &mut [u8])
    -> Result<usize, TokenizerError>
{
    let count = decomposition_batch::guarded(template, used, chars)?;
    let written = compose_chars(chars, count);
    encode_chars(&chars[..written], bytes)
}

""" + marker)
    encoder = src / "tokenizer_encode.rs"
    shutil.copyfile(Path(__file__).with_name("guarded_template.rs"), src / "guarded_template.rs")
    replace(encoder, "use super::verified_normalization::normalize;", """use super::verified_normalization::normalize;
#[cfg(feature = "v3-oblivious")]
use crate::tokenizer;
#[cfg(feature = "v3-oblivious")]
#[path = "guarded_template.rs"] mod guarded_template;""")
    replace(encoder, "fn encode_inner(text: &str,", "fn encode_inner(text: &str, template: Option<&[u8; 136]>,")
    replace(encoder, "let len = normalize(text,scratch,normalized)?;", """#[cfg(feature = "v3-oblivious")]
    let len = match template {
        Some(buffer) => super::verified_normalization::normalize_guarded(buffer,text.len(),scratch,normalized)?,
        None => normalize(text,scratch,normalized)?,
    };
    #[cfg(not(feature = "v3-oblivious"))]
    let len = normalize(text,scratch,normalized)?;""")
    # One cleanup path for both the general encoder and the V3-specific entry.
    replace(encoder, "    clear_words(output);\n    let result = encode_inner(text,output,scratch,normalized);", """    encode_selected(text,None,output,scratch,normalized)
}

#[cfg(feature = "v3-oblivious")]
pub(crate) fn encode_template(template: &[u8;136], used: usize, output: &mut [u32],
    scratch: &mut [u32], normalized: &mut [u8]) -> Result<usize,TokenizerError>
{
    let text = guarded_template::text(template,used)?;
    encode_selected(text,Some(template),output,scratch,normalized)
}

fn encode_selected(text: &str, template: Option<&[u8;136]>, output: &mut [u32],
    scratch: &mut [u32], normalized: &mut [u8]) -> Result<usize,TokenizerError>
{
    clear_words(output);
    let result = encode_inner(text,template,output,scratch,normalized);""")
    prompt = src / "v3_prompt.rs"
    replace(prompt, "let mut template = [0u8; TEMPLATE_BYTES];", "let mut template = [0u8; TEMPLATE_BYTES + 3];")
    replace(prompt, "format_chat(None, user, &mut template)?", "format_chat(None, user, &mut template[..TEMPLATE_BYTES])?")
    replace(prompt, "    let text = tokenizer::utf8(&template[..used])?;\n", "")
    replace(prompt, "    assert(text.spec_bytes() == tokenizer::format_bytes(None,user.spec_bytes()));\n", "")
    replace(prompt, "tokenizer::encode(text, ids,", "tokenizer::verified_encode::encode_template(&template, used, ids,")


def use_formatted_input(src, replace):
    encoder = src / "tokenizer_encode.rs"
    shutil.copyfile(Path(__file__).with_name("formatted_template.rs"), src / "formatted_template.rs")
    replace(encoder, '#[path = "guarded_template.rs"] mod guarded_template;',
            '#[path = "formatted_template.rs"] pub(crate) mod formatted_template;')
    replace(encoder, "fn encode_inner(text: &str, template: Option<&[u8; 136]>,", """fn encode_inner(text: EncoderInput,""")
    replace(encoder, "#[verifier::rlimit(20)]\nfn encode_inner", """enum EncoderInput<'a> {
    Text(&'a str),
    #[cfg(feature = "v3-oblivious")]
    Formatted(formatted_template::Formatted<'a>),
}

impl EncoderInput<'_> {
    spec fn spec_bytes(&self) -> Seq<u8> {
        match self {
            Self::Text(s) => s.spec_bytes(),
            #[cfg(feature = "v3-oblivious")]
            Self::Formatted(view) => view.content(),
        }
    }
}

#[verifier::rlimit(20)]
fn encode_inner""")
    replace(encoder, """    #[cfg(feature = "v3-oblivious")]
    let len = match template {
        Some(buffer) => super::verified_normalization::normalize_guarded(buffer,text.len(),scratch,normalized)?,
        None => normalize(text,scratch,normalized)?,
    };
    #[cfg(not(feature = "v3-oblivious"))]
    let len = normalize(text,scratch,normalized)?;""", """    let len = match text {
        EncoderInput::Text(s) => normalize(s,scratch,normalized)?,
        #[cfg(feature = "v3-oblivious")]
        EncoderInput::Formatted(ref view) => {
            let (buffer,used) = view.parts();
            super::verified_normalization::normalize_guarded(buffer,used,scratch,normalized)?
        }
    };""")
    replace(encoder, "encode_selected(text,None,", "encode_selected(EncoderInput::Text(text),")
    replace(encoder, "fn encode_template(template: &[u8;136], used: usize,", "fn encode_template(view: formatted_template::Formatted,")
    replace(encoder, "    let text = guarded_template::text(template,used)?;\n    encode_selected(text,Some(template),",
            "    encode_selected(EncoderInput::Formatted(view),")
    replace(encoder, "fn encode_selected(text: &str, template: Option<&[u8;136]>,", "fn encode_selected(text: EncoderInput,")
    replace(encoder, "encode_inner(text,template,", "encode_inner(text,")
    prompt = src / "v3_prompt.rs"
    replace(prompt, "let used = tokenizer::format_chat(None, user, &mut template[..TEMPLATE_BYTES])?;",
            "let view = tokenizer::verified_encode::formatted_template::format(user, &mut template)?;")
    replace(prompt, "encode_template(&template, used,", "encode_template(view,")


def direct_prompt_read(dest, replace):
    boundary = dest / "tee/boundary/src"
    shutil.copyfile(Path(__file__).with_name("template_reader.rs"), boundary / "template_reader.rs")
    with (boundary / "prompt.rs").open("a") as prompt_module:
        prompt_module.write('\n#[path="template_reader.rs"] pub mod template_reader;\n')
    src = dest / "src"
    shutil.copyfile(Path(__file__).with_name("in_place_format.rs"), src / "in_place_format.rs")
    replace(src / "fixed_suffix.rs", "const SUFFIX:", "pub(super) const SUFFIX:")
    replace(src / "fixed_suffix.rs", "fn place(", "pub(super) fn place(")
    constructor = src / "formatted_template.rs"
    replace(constructor, "mod fixed_suffix;", 'mod fixed_suffix;\n#[path="in_place_format.rs"] pub(crate) mod in_place_format;')
    prompt = src / "v3_prompt.rs"
    marker = "/// The count and unused slots are private"
    replace(prompt, marker, """pub fn prepare_read(template:&mut [u8;136],len:usize,ids:&mut [u32;PREFILL_SLOTS])
    -> Result<usize,TokenizerError>
{
    tokenizer::verified_core::clear_words(ids);
    let view=tokenizer::verified_encode::formatted_template::in_place_format::finish(template,len)?;
    encode_view(view,ids)
}

fn encode_view(view:tokenizer::verified_encode::formatted_template::Formatted,ids:&mut [u32;PREFILL_SLOTS])
    -> Result<usize,TokenizerError>
{
    let mut scratch=[0u32;PREFILL_SLOTS];
    let mut normalized=[0u8;PREFILL_SLOTS];
    tokenizer::verified_encode::encode_template(view,ids,&mut scratch,&mut normalized)
}

""" + marker)
    replace(prompt, """    let mut scratch = [0u32; PREFILL_SLOTS];
    let mut normalized = [0u8; PREFILL_SLOTS];
    let result = tokenizer::verified_encode::encode_template(view, ids, &mut scratch, &mut normalized);""",
            "    let result = encode_view(view,ids);")
    for binary in ("client.rs", "mailbox-encode.rs"):
        path = dest / "tee/nitro/src/bin" / binary
        replace(path, """// Allocate the full bound before any plaintext is read. A growing Vec can
// leave an earlier prompt copy in an allocator block that Zeroizing never sees.
fn read_prompt(input: impl Read) -> std::io::Result<Zeroizing<Vec<u8>>> {
    let mut bytes = Zeroizing::new(vec![0; MAX_INPUT + 1]);
    let filled = confined_boundary::prompt::read_to_limit(&mut PromptSource(input), &mut bytes)?""", """#[cfg_attr(test,derive(Debug))]
struct PromptInput {
    template: Box<Zeroizing<[u8;136]>>,
    filled: usize,
}

#[cfg(test)]
impl PromptInput {
    fn as_slice(&self) -> &[u8] { &self.template[17..17+self.filled] }
}

fn read_prompt(input: impl Read) -> std::io::Result<PromptInput> {
    let mut template=Box::new(Zeroizing::new([0u8;136]));
    let filled = confined_boundary::prompt::template_reader::read_into(&mut PromptSource(input), &mut template)?""")
        replace(path, "    bytes.truncate(filled);\n    Ok(bytes)", "    Ok(PromptInput{template,filled})")
        text = path.read_text()
        for before, after in (
            ("let input = read_prompt(", "let mut input = read_prompt("),
            ("v3_prompt::prepare(std::str::from_utf8(&input)?, &mut ids)",
             "v3_prompt::prepare_read(&mut input.template, input.filled, &mut ids)")
        ):
            if text.count(before) != (2 if binary == "client.rs" else 1):
                raise ValueError(f"unexpected prompt preparation in {binary}")
            text = text.replace(before,after)
        path.write_text(text)


def build_sources(dest, genuine, *, aligned_tables=False, contiguous=False, scan_decomposition=False, pad_decomposition=False, byte_slots=False, borrowed_template=False, formatted_input=False, fixed_suffix=False, direct_input=False, fixed_utf8=False, scan_combining=False, fixed_order=False, fixed_composition=False, fixed_normalized_bytes=False, byte_tokenizer=False, cache_categories=False, fixed_piece=False, fixed_added=False, added_positions=False, segment_schedule=False, bpe_tables=False, record_bpe=False, pad_rejections=False, fixed_initialization=False, paired_bpe=False, piece_budget=False, full_output=False, record_merges=False, ordered_packing=False, fixed_position_packing=False, admitted_ordering=False, canonical_input=False, verified_canonical_batch=False, contiguous_receipt=False, atomic_release=False, public_notification=False, placed_notification=False, isolated_latch=False, stack_latch=False, preloaded_input=False, early_cutoff=False, independent_service_poll=False, public_lifetime_seconds=None, specialize_worker_initializer=False):
    if specialize_worker_initializer and not independent_service_poll:
        raise ValueError("worker specialization requires --independent-service-poll")
    if public_lifetime_seconds is not None and not independent_service_poll:
        raise ValueError("public lifetime requires --independent-service-poll")
    verified_canonical_batch = verified_canonical_batch or admitted_ordering
    fixed_position_packing = fixed_position_packing or admitted_ordering
    preloaded_input = preloaded_input or early_cutoff
    stack_latch = stack_latch or preloaded_input
    if isolated_latch and stack_latch:
        raise ValueError("choose one readiness latch storage profile")
    placed_notification = placed_notification or isolated_latch or stack_latch
    public_notification = public_notification or placed_notification
    atomic_release = atomic_release or public_notification
    contiguous_receipt = contiguous_receipt or atomic_release or verified_canonical_batch
    canonical_input = canonical_input or contiguous_receipt
    contiguous = contiguous or contiguous_receipt
    ordered_packing = ordered_packing or fixed_position_packing or canonical_input
    record_merges = record_merges or ordered_packing
    full_output = full_output or record_merges
    piece_budget = piece_budget or full_output
    paired_bpe = paired_bpe or piece_budget
    fixed_initialization = fixed_initialization or paired_bpe
    pad_rejections = pad_rejections or fixed_initialization
    record_bpe = record_bpe or pad_rejections
    bpe_tables = bpe_tables or record_bpe
    segment_schedule = segment_schedule or bpe_tables
    added_positions = added_positions or segment_schedule
    fixed_added = fixed_added or added_positions
    fixed_piece = fixed_piece or fixed_added
    cache_categories = cache_categories or fixed_piece
    byte_tokenizer = byte_tokenizer or cache_categories
    fixed_normalized_bytes = fixed_normalized_bytes or byte_tokenizer
    fixed_composition = fixed_composition or fixed_normalized_bytes
    fixed_order = fixed_order or fixed_composition
    scan_combining = scan_combining or fixed_order
    fixed_utf8 = fixed_utf8 or scan_combining
    direct_input = direct_input or fixed_utf8
    fixed_suffix = fixed_suffix or direct_input
    formatted_input = formatted_input or fixed_suffix
    borrowed_template = borrowed_template or formatted_input
    byte_slots = byte_slots or borrowed_template
    overlay = runpy.run_path(str(Path(__file__).with_name("stage.py")))
    stage = overlay["stage"]
    options = dict(integer_divider=True, timed_request=True, timed_response=True, borrowed_records=True,
                   timed_poll=True, absolute_poll=True, separate_deadlines=True, readiness_checkpoint=True,
                   fixed_checkpoint_record=True, padded_notification=True, prearmed_notification=True,
                   prepare_at_cut=True, public_dispatcher=True, independent_service_poll=independent_service_poll,
                   uniform_reply_failure=True)
    stage(genuine, **options)
    stage(dest, **options, cover_transport=True, local_receipt_cut=True, mailbox_admission=True,
          prepared_mailbox=True)
    if aligned_tables or contiguous:
        align_tokenizer_tables(dest)
    if scan_decomposition or pad_decomposition or byte_slots:
        install_decomposition_scan(dest, verified=verified_canonical_batch)
    if pad_decomposition or byte_slots:
        src = dest / "src"
        shutil.copyfile(Path(__file__).with_name("decomposition_batch.rs"), src / "decomposition_batch.rs")
        normalization = src / "tokenizer_normalization.rs"
        replace = overlay["replace"]
        replace(normalization, "use vstd::prelude::*;",
                '#[cfg(feature = "v3-oblivious")]\n#[path = "decomposition_batch.rs"] mod decomposition_batch;\nuse vstd::prelude::*;')
        replace(normalization, "let used = match decompose_text(text, chars)", """#[cfg(feature = "v3-oblivious")]
    let decomposed = if text.len() <= crate::v3_prompt::TEMPLATE_BYTES {
        decomposition_batch::bounded(text, chars)
    } else {
        decompose_text(text, chars)
    };
    #[cfg(not(feature = "v3-oblivious"))]
    let decomposed = decompose_text(text, chars);
    let used = match decomposed""")
        if byte_slots:
            install_byte_slots(src, replace)
            if borrowed_template:
                borrow_template(src, replace)
                if formatted_input:
                    use_formatted_input(src, replace)
                    if fixed_suffix:
                        shutil.copyfile(Path(__file__).with_name("fixed_suffix.rs"), src / "fixed_suffix.rs")
                        constructor = src / "formatted_template.rs"
                        replace(constructor, "use super::{tokenizer,TokenizerError};",
                                '#[path = "fixed_suffix.rs"] mod fixed_suffix;\nuse super::{tokenizer,TokenizerError};')
                        replace(constructor, "    let prefix=&mut buffer[..133];\n    let used=tokenizer::format_chat(None,user,prefix)?;",
                                "    let used=fixed_suffix::format_into(user,buffer)?;")
    if scan_combining:
        src = dest / "src"
        shutil.copyfile(Path(__file__).with_name("combining_scan.rs"), src / "combining_scan.rs")
        normalization = src / "tokenizer_normalization.rs"
        replace(normalization, "use vstd::prelude::*;",
                '#[path = "combining_scan.rs"] mod combining_scan;\nuse vstd::prelude::*;')
        replace(normalization, """    match single_record(COMBINING, 2, cp) {
        Some(at) => word(COMBINING, at + 1), None => 0,
    }""", "    combining_scan::lookup(COMBINING, cp, 0, 810)")
    if fixed_order:
        for name in ("ordered_batch.rs", "fixed_order.rs"):
            shutil.copyfile(Path(__file__).with_name(name), src / name)
        replace(src / "decomposition_batch.rs", "struct Batch(", '#[path = "ordered_batch.rs"] pub(super) mod ordered_batch;\nstruct Batch(')
        replace(normalization, "decomposition_batch::guarded(template, used, chars)?",
                "decomposition_batch::ordered_batch::formatted(template, used, chars)?")
    if fixed_composition:
        for name in ("composition_scan", "fixed_composition"):
            shutil.copyfile(Path(__file__).with_name(name + ".rs"), src / (name + ".rs"))
            replace(normalization, "use vstd::prelude::*;",
                    f'#[path = "{name}.rs"] mod {name};\nuse vstd::prelude::*;')
        replace(normalization, "let written = compose_chars(chars, count);",
                """let written = if chars.len() >= 165 {
        fixed_composition::bounded(chars, count)
    } else {
        compose_chars(chars, count)
    };""")
    if fixed_normalized_bytes:
        shutil.copyfile(Path(__file__).with_name("fixed_normalized_bytes.rs"), src / "fixed_normalized_bytes.rs")
        replace(normalization, "use vstd::prelude::*;",
                '#[path = "fixed_normalized_bytes.rs"] mod fixed_normalized_bytes;\nuse vstd::prelude::*;')
        replace(normalization, "    encode_chars(&chars[..written], bytes)\n}\n\npub fn normalize(",
                """    if chars.len() >= 165 && bytes.len() == 261 {
        fixed_normalized_bytes::bounded(chars, written, bytes)
    } else {
        encode_chars(&chars[..written], bytes)
    }
}

pub fn normalize(""")
    if byte_tokenizer:
        runpy.run_path(str(Path(__file__).with_name("stage_byte_tokenizer.py")))["install"](src, cache_categories=cache_categories, fixed_piece=fixed_piece, fixed_added=fixed_added, added_positions=added_positions, segment_schedule=segment_schedule, bpe_tables=bpe_tables, record_bpe=record_bpe, fixed_initialization=fixed_initialization, paired_bpe=paired_bpe, piece_budget=piece_budget, full_output=full_output, record_merges=record_merges, ordered_packing=ordered_packing, fixed_position_packing=fixed_position_packing)
        if cache_categories:
            replace(normalization, "use vstd::prelude::*;",
                    '#[path = "category_cache.rs"] mod category_cache;\nuse vstd::prelude::*;')
        for name in ("normalized_view", "byte_pieces", "byte_tokenizer", "byte_emission"):
            replace(normalization, "use vstd::prelude::*;",
                    f'#[path = "{name}.rs"] mod {name};\nuse vstd::prelude::*;')
        marker = '#[cfg(feature = "v3-oblivious")]\npub(super) fn normalize_guarded'
        replace(normalization, marker, """#[cfg(feature = "v3-oblivious")]
pub(super) fn encode_guarded(template:&[u8;136],used:usize,chars:&mut [u32],bytes:&mut [u8],output:&mut [u32])
    -> Result<usize,TokenizerError>
{
    let count=decomposition_batch::ordered_batch::formatted(template,used,chars)?;
    let written=fixed_composition::bounded(chars,count);
    byte_emission::encode_composed(chars,written,bytes,output)
}

""" + marker)
        invocation = "super::verified_normalization::normalize_guarded(buffer,used,scratch,normalized)?"
        replace(src / "tokenizer_encode.rs", invocation, """if scratch.len()>=165 && normalized.len()==261 {
                return super::verified_normalization::encode_guarded(buffer,used,scratch,normalized,output);
            }
            """ + invocation)
    if contiguous:
        contiguous_request(dest, overlay["replace"])
    if contiguous_receipt:
        example = dest / "tee/nitro/examples/check_latch_clock"
        example.mkdir()
        shutil.copyfile(Path(__file__).with_name("check_latch_clock.rs"), example / "main.rs")
        receipt = dest / "tee/boundary/src/receipt.rs"
        shutil.copyfile(Path(__file__).with_name("contiguous_receipt.rs"), receipt.with_name("contiguous_receipt.rs"))
        replace = overlay["replace"]
        replace(receipt, "verus! {", '#[path="contiguous_receipt.rs"] mod contiguous_receipt;\n\nverus! {')
        replace(receipt, "effects::write_frame(io,&digest,32).is_err()", "!contiguous_receipt::send(io,&digest)")
    bins = Path("tee/nitro/src/bin")
    cover_path = dest / bins / "client.rs"
    real_path = genuine / bins / "client.rs"
    real = real_path.read_text()
    cover = cover_path.read_text()
    prepare = "fn prepare_request("
    run = "fn run()"
    imports = "    use confined_inference::"
    arm = "    let release = request_release::RequestRelease::after_authentication()?;\n"
    finish = "\n#[cfg(test)]"
    if (real[:real.index(prepare)] != cover[:cover.index(prepare)] or
            real[real.index(run):real.index(imports, real.index(run))] !=
            cover[cover.index(run):cover.index(imports, cover.index(run))]):
        raise ValueError("client authentication prefixes differ")
    shutil.copytree(real_path.parent / "client_checkpoint", cover_path.parent / "genuine_checkpoint")
    if atomic_release:
        from stage_atomic_release import install
        install(dest, overlay["replace"])
    # The common run function owns the authenticated socket and session. Each
    # role enters its original post-authentication path with those same values.
    parts = [cover[:cover.index(prepare)], "mod genuine_checkpoint;\n\n"]
    for src, name in ((real, "genuine"), (cover, "cover")):
        if src.count(arm) != 1 or src.count(prepare) != 1 or src.count(run) != 1:
            raise ValueError(f"unexpected {name} client entry points")
        parts.append(src[src.index(prepare):src.index(run)].replace(prepare, f"fn prepare_{name}("))
        post = src[src.index(arm) + len(arm):src.index(finish)]
        post = post.replace("prepare_request(", f"prepare_{name}(")
        if name == "genuine":
            post = post.replace("client_checkpoint::", "genuine_checkpoint::")
        parts.extend([f"#[inline(never)]\nfn {name}_request(mut stream: TcpStream, session: confined_tee::channel::ClientSession,\n",
                      "    release: request_release::RequestRelease) -> Result<(), Box<dyn std::error::Error>> {\n",
                      src[src.index(imports, src.index(run)):src.index(arm)], post])
    parts += [cover[cover.index(run):cover.index(imports, cover.index(run))], arm,
              '''    match std::env::var("V3_TRUSTED_CLIENT_ROLE").as_deref() {
        Ok("genuine") => genuine_request(stream, session, release),
        Ok("cover") => cover_request(stream, session, release),
        _ => Err("missing or invalid trusted client role".into()),
    }
}
''', cover[cover.index(finish):]]
    cover_path.write_text("".join(parts))
    if public_notification:
        from stage_public_notification import install as install_public
        install_public(dest, overlay["replace"])
        if placed_notification:
            from stage_public_notification import place
            place(dest, overlay["replace"])
        if isolated_latch or stack_latch:
            from stage_public_notification import isolate_latch
            isolate_latch(dest, overlay["replace"], stack=stack_latch)
    if direct_input:
        direct_prompt_read(dest, overlay["replace"])
        if fixed_utf8:
            src = dest / "src"
            shutil.copyfile(Path(__file__).with_name("fixed_utf8.rs"), src / "fixed_utf8.rs")
            reader = src / "in_place_format.rs"
            replace(reader, "use vstd::prelude::*;",
                    '#[path="fixed_utf8.rs"] mod fixed_utf8;\nuse vstd::prelude::*;')
            replace(reader, """    let input=&buffer[17..17+len];
    assert(input@ =~= user);
    tokenizer::utf8(input)?;""", """    if !fixed_utf8::valid(buffer,len) { return Err(TokenizerError::InvalidToken); }""")

    if pad_rejections:
        src = dest / "src"
        shutil.copyfile(Path(__file__).with_name("rejection_padding.rs"), src / "rejection_padding.rs")
        replace(src / "in_place_format.rs", '#[path="fixed_utf8.rs"] mod fixed_utf8;',
                '#[path="fixed_utf8.rs"] mod fixed_utf8;\n#[path="rejection_padding.rs"] pub(crate) mod rejection_padding;')
        prompt = src / "v3_prompt.rs"
        replace(prompt, "pub fn prepare_read(", """pub fn prepare_padded_read(template:&mut [u8;136],len:usize,ids:&mut [u32;PREFILL_SLOTS])
    -> Result<usize,TokenizerError>
{
    use tokenizer::verified_encode::formatted_template::in_place_format::rejection_padding;
    if len>INPUT_BYTES {return prepare_read(template,len,ids);}
    let (selected,valid)=rejection_padding::select(template,len);
    let result=prepare_read(template,selected,ids);
    rejection_padding::finish(ids,valid,result)
}

#[inline(never)]
pub fn prepare_read(""")
        if canonical_input:
            if verified_canonical_batch:
                install_canonical_batch(src, replace)
                if admitted_ordering:
                    runpy.run_path(str(Path(__file__).with_name("stage_admitted_ordering.py")))["install"](src, replace)
                if fixed_position_packing:
                    replace(src / "tokenizer_encode.rs", "#[verifier::rlimit(75)]\nfn encode_inner",
                            "#[verifier::rlimit(350)]\nfn encode_inner")
            shutil.copyfile(Path(__file__).with_name("canonical_input.rs"), src / "canonical_input.rs")
            replace(src / "in_place_format.rs", 'use vstd::prelude::*;',
                    '#[path="canonical_input.rs"] pub(crate) mod canonical_input;\nuse vstd::prelude::*;')
            replace(prompt, "rejection_padding::select(template,len)",
                    "tokenizer::verified_encode::formatted_template::in_place_format::canonical_input::select(template,len)")
        for name in ("client.rs", "mailbox-encode.rs"):
            path = dest / "tee/nitro/src/bin" / name
            text = path.read_text()
            if "v3_prompt::prepare_read(" not in text:
                raise ValueError(f"missing bounded reader in {path}")
            path.write_text(text.replace("v3_prompt::prepare_read(", "v3_prompt::prepare_padded_read("))

        client = dest / "tee/nitro/src/bin/client.rs"
        reject = """    if accepted != [1] {
        return Err("private prompt preparation failed".into());
    }
"""
        receive = "    owner.read_exact(&mut accepted)?;\n"
        replace(client, receive + reject + '    let mut input = read_prompt(b"hello".as_slice())?;',
                '    let mut input = read_prompt(b"hello".as_slice())?;')
        cover, body = client.read_text().split("fn prepare_cover(", 1)
        call = "    let used = v3_prompt::prepare_padded_read(&mut input.template, input.filled, &mut ids)"
        old = call + '\n        .map_err(|_| "V3 input rejected")?;'
        if body.count(old) != 1:
            raise ValueError("missing cover encoder result")
        body = body.replace(old, call.replace("let used", "let encoded") + ";\n" + receive + reject
                            + '    let used = encoded.map_err(|_| "V3 input rejected")?;')
        client.write_text(cover + "fn prepare_cover(" + body)

    if preloaded_input:
        from stage_preloaded_input import install
        install(dest)
        if admitted_ordering:
            from stage_refused_records import install as install_refused_records
            install_refused_records(dest, replace)
    if early_cutoff:
        from stage_preloaded_input import install_early_cutoff
        install_early_cutoff(dest)
    if independent_service_poll:
        supervised = runpy.run_path(str(Path(__file__).with_name("stage_supervised_model.py")))
        supervised["qualify_cover"](dest/"tee/nitro/src/bin/client.rs")
        if specialize_worker_initializer:
            supervised["specialize_initializer"](dest/"tee/nitro/src/protocol.rs")
    if public_lifetime_seconds is not None:
        runpy.run_path(str(Path(__file__).with_name("stage_public_lifetime.py")))["install"](dest, public_lifetime_seconds)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dest", type=Path)
    parser.add_argument("genuine_stage", type=Path)
    parser.add_argument("--admitted-ordering", action="store_true", help="consume the verified capacity contract in the fixed-position ordering path")
    parser.add_argument("--aligned-tables", action="store_true")
    parser.add_argument("--contiguous-request", action="store_true", help="use aligned tables and write the framed request as one slice")
    parser.add_argument("--scan-decomposition", action="store_true", help="scan all decomposition rows per scalar")
    parser.add_argument("--pad-decomposition", action="store_true", help="run one full decomposition scan per public template slot")
    parser.add_argument("--byte-slots", action="store_true", help="decode a UTF-8 window at every public batch position")
    parser.add_argument("--borrowed-template", action="store_true", help="borrow the formatted buffer for the byte-slot packer")
    parser.add_argument("--formatted-input", action="store_true", help="consume the verified formatter output directly")
    parser.add_argument("--fixed-suffix", action="store_true", help="place the chat suffix on a fixed address schedule")
    parser.add_argument("--direct-input", action="store_true", help="read the bounded prompt directly into the template")
    parser.add_argument("--fixed-utf8", action="store_true", help="validate all 64 input positions before formatting")
    parser.add_argument("--scan-combining", action="store_true", help="visit every combining-class search node on each lookup")
    parser.add_argument("--fixed-order", action="store_true", help="order formatted input on a fixed 165-slot schedule")
    parser.add_argument("--fixed-composition", action="store_true", help="compose all 165 ordered slots on a fixed schedule")
    parser.add_argument("--fixed-normalized-bytes", action="store_true", help="encode the composed prefix on a fixed UTF-8 schedule")
    parser.add_argument("--byte-tokenizer", action="store_true", help="tokenize the verified normalized byte prefix directly")
    parser.add_argument("--cache-categories", action="store_true", help="classify all normalized byte slots on a public schedule")
    parser.add_argument("--early-cutoff",action="store_true",help="skip private preparation on an already impossible release")
    parser.add_argument("--preloaded-input",action="store_true",help="read one fixed local record on the stack-latch profile")
    parser.add_argument("--stack-latch",action="store_true",help="reserve the aligned readiness line before selecting the client role")
    parser.add_argument("--isolated-latch",action="store_true",help="give each placed dispatcher a dedicated aligned readiness allocation")
    parser.add_argument("--placed-notification",action="store_true",help="bind the shared notification thread to its enrolled CPU")
    parser.add_argument("--public-notification",action="store_true",help="run both atomic release roles through one linked public thread")
    parser.add_argument("--atomic-release", action="store_true", help="consume the one-time readiness slot with one atomic exchange")
    parser.add_argument("--contiguous-receipt", action="store_true", help="submit a single fixed 36-byte receipt slice in both canonical client roles")
    parser.add_argument("--specialize-worker-initializer", action="store_true", help="compile the supervised evaluator with its concrete FP initializer")
    parser.add_argument("--public-lifetime-seconds", type=int, help="retire the independently supervised enclave after this public parent lifetime")
    parser.add_argument("--independent-service-poll", action="store_true", help="select the independently timed cancellation and response service")
    parser.add_argument("--verified-canonical-batch", action="store_true", help="stage the separately verified decomposition sweep in the contiguous canonical client")
    parser.add_argument("--canonical-input", action="store_true", help="canonicalize the full bounded input allocation after validation")
    parser.add_argument("--fixed-position-packing", action="store_true", help="pack the normalized record using one masked physical-position loop")
    parser.add_argument("--ordered-packing", action="store_true", help="consume one schedule row, piece scan and store per bounded byte")
    parser.add_argument("--record-merges", action="store_true", help="reduce all bounded Qwen pieces on one schedule")
    parser.add_argument("--full-output", action="store_true", help="copy tokens through fixed arrays at deployment capacity")
    parser.add_argument("--piece-budget", action="store_true", help="pad piece traversals across the complete record")
    parser.add_argument("--paired-bpe", action="store_true", help="run initialization and merge kernels in one public order")
    parser.add_argument("--fixed-initialization", action="store_true", help="pad BPE initialization reads and writes across the record")
    parser.add_argument("--pad-rejections", action="store_true", help="complete the record BPE workload on bounded malformed input")
    parser.add_argument("--record-bpe", action="store_true", help="prepare all BPE byte pairs and run 260 reduction rounds per record")
    parser.add_argument("--bpe-tables", action="store_true", help="use a public traversal for each BPE table lookup")
    parser.add_argument("--segment-schedule", action="store_true", help="schedule outer tokenizer positions in public order")
    parser.add_argument("--added-positions", action="store_true", help="evaluate added tokens at every public position")
    parser.add_argument("--fixed-added", action="store_true", help="check all public added tokens per recognition call")
    parser.add_argument("--fixed-piece", action="store_true", help="compute each plain piece length with seven full cache sweeps")
    args = parser.parse_args()
    build_sources(args.dest, args.genuine_stage, aligned_tables=args.aligned_tables, contiguous=args.contiguous_request,
                  scan_decomposition=args.scan_decomposition, pad_decomposition=args.pad_decomposition,
                  byte_slots=args.byte_slots, borrowed_template=args.borrowed_template, formatted_input=args.formatted_input, fixed_suffix=args.fixed_suffix, direct_input=args.direct_input, fixed_utf8=args.fixed_utf8, scan_combining=args.scan_combining, fixed_order=args.fixed_order, fixed_composition=args.fixed_composition, fixed_normalized_bytes=args.fixed_normalized_bytes, byte_tokenizer=args.byte_tokenizer, cache_categories=args.cache_categories, fixed_piece=args.fixed_piece, fixed_added=args.fixed_added, added_positions=args.added_positions, segment_schedule=args.segment_schedule, bpe_tables=args.bpe_tables, record_bpe=args.record_bpe, pad_rejections=args.pad_rejections, fixed_initialization=args.fixed_initialization, paired_bpe=args.paired_bpe, piece_budget=args.piece_budget, full_output=args.full_output, record_merges=args.record_merges, ordered_packing=args.ordered_packing, fixed_position_packing=args.fixed_position_packing, admitted_ordering=args.admitted_ordering, canonical_input=args.canonical_input, verified_canonical_batch=args.verified_canonical_batch, contiguous_receipt=args.contiguous_receipt, atomic_release=args.atomic_release, public_notification=args.public_notification, placed_notification=args.placed_notification, isolated_latch=args.isolated_latch, stack_latch=args.stack_latch, preloaded_input=args.preloaded_input, early_cutoff=args.early_cutoff, independent_service_poll=args.independent_service_poll, public_lifetime_seconds=args.public_lifetime_seconds, specialize_worker_initializer=args.specialize_worker_initializer)
