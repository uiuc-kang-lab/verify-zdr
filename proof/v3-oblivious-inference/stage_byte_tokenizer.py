"""Instantiate the existing token and BPE drivers over a borrowed normalized-byte view."""
from pathlib import Path
import shutil


def between(text, first, after):
    i = text.index(first)
    return text[i:text.index(after, i)]


def install(src, *, cache_categories=False, fixed_piece=False, fixed_added=False, added_positions=False, segment_schedule=False, bpe_tables=False, record_bpe=False, fixed_initialization=False, paired_bpe=False, piece_budget=False, full_output=False, record_merges=False, ordered_packing=False, fixed_position_packing=False):
    ordered_packing = ordered_packing or fixed_position_packing
    record_merges = record_merges or ordered_packing
    full_output = full_output or record_merges
    piece_budget = piece_budget or full_output
    paired_bpe = paired_bpe or piece_budget
    fixed_initialization = fixed_initialization or paired_bpe
    record_bpe = record_bpe or fixed_initialization
    bpe_tables = bpe_tables or record_bpe
    segment_schedule = segment_schedule or bpe_tables
    added_positions = added_positions or segment_schedule
    fixed_added = fixed_added or added_positions
    fixed_piece = fixed_piece or fixed_added
    cache_categories = cache_categories or fixed_piece
    here = Path(__file__).resolve().parent
    for name in ("normalized_view.rs", "byte_slots.rs", "byte_pieces.rs", "byte_emission.rs"):
        shutil.copyfile(here / name, src / name)
    source = (here.parents[1] / "src/tokenizer_encode.rs").read_text()
    # Reuse the enrolled search, segmentation and output-capacity rules.
    parts = [
        between(source, "fn starts_with(", "#[verifier::opaque]"),
        between(source, "fn added_at(", "#[verifier::opaque]"),
        between(source, "fn plain_end(", "pub open spec fn prepend"),
        between(source, "fn encode_plain(", "#[verifier::rlimit(20)]\nfn encode_inner"),
    ]
    outer = between(source, "    let input_bytes = input.as_bytes();", "/// Exact ordinary-return")
    outer = outer.replace("            normalized.len()==old(normalized).len(),\n", "")
    outer = outer.replace("            normalize_model(text.spec_bytes(),old(scratch).len() as nat,old(normalized).len() as nat)==Ok(input.spec_bytes()),\n", "")
    parts.append("""pub(crate) fn encode(input:Text, output:&mut[u32], scratch:&mut[u32])
    -> (result:Result<usize,TokenizerError>)
    requires zero_words(old(output)@),
    ensures final(output).len()==old(output).len(), final(scratch).len()==old(scratch).len(),
        match result {
            Ok(n)=>n<=final(output).len() &&
                encode_tokens(input.spec_bytes(),old(scratch).len() as nat,old(output).len() as nat)
                    ==Ok(final(output)@.take(n as int)) && zero_words(final(output)@.skip(n as int)),
            Err(e)=>encode_tokens(input.spec_bytes(),old(scratch).len() as nat,old(output).len() as nat)==Err(e),
        },
{
""" + outer)
    driver = "\n".join(parts).replace("text: &str", "text: Text").replace("input: &str", "input: Text")
    (src / "byte_tokenizer.rs").write_text("""//! Generated from the pinned tokenizer driver by stage_byte_tokenizer.py.
use super::{normalized_view::Text,byte_pieces::length as piece_len};
use crate::tokenizer::{TokenizerError,BASE_VOCABULARY,VOCABULARY,
    verified_tables::token_bytes,verified_bpe::bpe};
#[cfg(verus_keep_ghost)]
use crate::tokenizer::{verified_encode::*,verified_core::zero_words,verified_bpe::bpe_model,
    verified_pieces::piece_model};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::*;
verus! {
broadcast use vstd::seq_lib::group_seq_properties;
""" + driver + "}\n")

    if cache_categories:
        shutil.copyfile(here / "category_cache.rs", src / "category_cache.rs")
        pieces = src / "byte_pieces.rs"
        text = pieces.read_text().replace("super::normalized_view::Text", "super::category_cache::Cached as Text")
        text = text[:text.index("fn category(")] + text[text.index("fn scan("):]
        text = text.replace("!accepts(cp,kind)", "!rest.head().accepts(kind)")
        text = text.replace("category(LETTERS,first)", "text.head().letter")
        text = text.replace("category(NUMBERS,first)", "text.head().number")
        pieces.write_text(text)
        driver = src / "byte_tokenizer.rs"
        driver.write_text(driver.read_text().replace("normalized_view::Text", "category_cache::Cached as Text"))
        emission = src / "byte_emission.rs"
        s = emission.read_text().replace("    let view=emit(chars,count,bytes)?;",
                """    let len=fixed_normalized_bytes::bounded(chars,count,bytes)?;
    let mut rows=[super::category_cache::EMPTY;261];
    let view=super::category_cache::Cached::build(bytes,len,&mut rows);""")
        s = s.replace("    super::byte_tokenizer::encode(view,output,chars)",
                """    let result=super::byte_tokenizer::encode(view,output,chars);
    super::category_cache::clear(&mut rows);
    result""")
        emission.write_text(s)

    if fixed_piece:
        shutil.copyfile(here / "fixed_piece.rs", src / "fixed_piece.rs")
        cache = src / "category_cache.rs"
        cache.write_text(cache.read_text() + '\n#[path="fixed_piece.rs"] pub(crate) mod fixed_piece;\n')
        pieces.write_text("pub(crate) use super::category_cache::fixed_piece::length;\n")
        driver.write_text(driver.read_text().replace("category_cache::Cached", "category_cache::fixed_piece::Full"))
        emission.write_text(emission.read_text().replace("category_cache::Cached::build", "category_cache::fixed_piece::Full::build"))

    if fixed_added:
        shutil.copyfile(here / "fixed_added.rs", src / "fixed_added.rs")
        s = driver.read_text()
        s = s[:s.index("fn starts_with(")] + s[s.index("fn plain_end("):]
        s = s.replace("fn plain_end(text: Text)", "fn plain_end(text: Text, raw:&[u8], off:usize)")
        s = s.replace("requires text.len() > 0,", """requires text.len() > 0, raw.len()==261, off+text.len()<=261,
        text.spec_bytes()==raw@.subrange(off as int,off+text.len()),""")
        s = s.replace("invariant 1 <= i <= text.len(),", """invariant raw.len()==261, off+text.len()<=261,
            text.spec_bytes()==raw@.subrange(off as int,off+text.len()), 1<=i<=text.len(),""")
        s = s.replace("invariant position <= input.len(),", """invariant raw.len()==261, input.len()<=261,
            input.spec_bytes()==raw@.take(input.len() as int), position<=input.len(),""")
        s = s.replace("if text.is_char_boundary(i) && bytes[i] == b'<' && added_at(text.split_at(i).1).is_some() {\n            return i;", """if text.is_char_boundary(i) && bytes[i] == b'<' {
            proof {
                valid_utf8_split(text.spec_bytes(),i as int);
                assert(text.spec_bytes().skip(i as int) =~= raw@.subrange(off+i,off+text.len()));
            }
            if fixed_added::added_at(raw,off+i,text.len()-i).1>0 {return i;}""")
        s = s.replace("fn encode(input:Text,", "fn encode(raw:&[u8], input:Text,")
        prefix, encode = s.split("pub(crate) fn encode(", 1)
        s = prefix + "pub(crate) fn encode(" + encode.replace("-> (result:Result<usize,TokenizerError>)\n    requires zero_words(old(output)@),", """-> (result:Result<usize,TokenizerError>)
    requires raw.len()==261, input.len()<=261,
        input.spec_bytes()==raw@.take(input.len() as int), zero_words(old(output)@),""")
        s = s.replace("if let Some((id,n)) = added_at(remaining)", """assert(remaining.spec_bytes() =~= raw@.subrange(position as int,input.len() as int));
        let (id,n)=fixed_added::added_at(raw,position,remaining.len());
        if n>0""")
        s = s.replace("plain_end(remaining)", "plain_end(remaining,raw,position)")
        driver.write_text(s + '\n#[path="fixed_added.rs"] mod fixed_added;\n')
        emission.write_text(emission.read_text().replace("::encode(view,", "::encode(bytes,view,"))

    if added_positions:
        fixed = src / "fixed_piece.rs"
        fixed.write_text(fixed.read_text().replace("fn pick(t:", "pub(crate) fn pick(t:"))
        shutil.copyfile(here / "added_positions.rs", src / "added_positions.rs")
        s = driver.read_text()
        s = s[:s.index("fn plain_end(")] + s[s.index("fn encode_plain("):]
        s = s.replace("fn encode(raw:&[u8],", "fn encode(markers:&added_positions::Rows,")
        s = s.replace("pub(crate) fn encode(", "#[verifier::rlimit(25)]\npub(crate) fn encode(")
        s = s.replace("raw.len()==261, input.len()<=261,", "input.len()<=261,")
        s = s.replace("input.spec_bytes()==raw@.take(input.len() as int)", "added_positions::describes(markers,input.spec_bytes())")
        start = s.index("        assert(remaining.spec_bytes() =~= raw@.")
        s = s[:start] + """        let (id,n,end)=added_positions::lookup(markers,position,input.len(),Ghost(input.spec_bytes()));
""" + s[s.index("        if n>0", start):]
        s = s.replace("            let end = plain_end(remaining,raw,position);\n", "")
        driver.write_text(s + '#[path="added_positions.rs"] pub(crate) mod added_positions;\n')
        emission.write_text(emission.read_text().replace(
            "let result=super::byte_tokenizer::encode(bytes,view,output,chars);", """let mut markers=[(0u32,0usize);261];
    super::byte_tokenizer::added_positions::fill(bytes,len,&mut markers);
    let result=super::byte_tokenizer::encode(&markers,view,output,chars);
    super::byte_tokenizer::added_positions::clear(&mut markers);"""))

    if segment_schedule:
        shutil.copyfile(here / "segment_schedule.rs", src / "segment_schedule.rs")
        s = driver.read_text()
        a, body = s.split("pub(crate) fn encode(", 1)
        body = body.replace("markers:&added_positions::Rows", "slots:&segment_schedule::Schedule")
        body = body.replace("added_positions::describes(markers", "segment_schedule::describes(slots")
        body = body.replace("    while position < input.len()", """    let mut index=0usize;
    while index<261""")
        body = body.replace("invariant input.len()<=261,", """invariant input.len()<=261, index<=261,
            position<input.len() ==> index<=position,""")
        body = body.replace("decreases input.len()-position,", "decreases 261-index,")
        body = body.replace("        let ghost prior_prefix", """        let slot=segment_schedule::read(slots,index);
        index+=1;
        if position!=index-1 || position==input.len() {continue;}
        proof {segment_schedule::entry(slots,input.spec_bytes(),position as int);}
        let ghost prior_prefix""")
        body = body.replace("let (id,n,end)=added_positions::lookup(markers,position,input.len(),Ghost(input.spec_bytes()));",
                            "let (id,n,end)=(slot.id,slot.size as usize,slot.end as usize-position);")
        body = body.replace("return Err(TokenizerError::OutputTooSmall);", "segment_schedule::drain(slots,index); return Err(TokenizerError::OutputTooSmall);")
        body = body.replace("let added=encode_plain(plain,scratch,tail)?;", """let added=match encode_plain(plain,scratch,tail) {
                Ok(n)=>n, Err(e)=>{segment_schedule::drain(slots,index);return Err(e);}
            };""")
        driver.write_text(a + "pub(crate) fn encode(" + body + '#[path="segment_schedule.rs"] pub(crate) mod segment_schedule;\n')
        emission.write_text(emission.read_text().replace(
            "let result=super::byte_tokenizer::encode(&markers,view,output,chars);", """let mut slots=[super::byte_tokenizer::segment_schedule::EMPTY;261];
    super::byte_tokenizer::segment_schedule::build(&markers,len,&mut slots,Ghost(view.spec_bytes()));""").replace(
            "super::byte_tokenizer::added_positions::clear(&mut markers);", """super::byte_tokenizer::added_positions::clear(&mut markers);
    let result=super::byte_tokenizer::encode(&slots,view,output,chars);
    super::byte_tokenizer::segment_schedule::clear(&mut slots);"""))

    if bpe_tables and not record_bpe:
        baseline = (here.parents[1] / "src/tokenizer_bpe.rs").read_text()
        body = baseline[baseline.index("pub fn bpe("):]
        body = body.replace("word(BYTE_TOKENS, bytes[i] as usize)", "bpe_tables::byte_token(bytes[i])")
        start = body.index("    let mut done")
        stop = body.index("    proof { reveal(reduced); }\n    assert(scratch", start)
        body = body[:start] + """    bpe_neighbors::init(cache,scratch,len);
    let mut rounds=len.saturating_sub(1);
    while rounds>0
        invariant len<=bytes.len()<=261, bytes.len()<=scratch.len(), rounds<=bytes.len(),
            rounds>0 ==> len>0, bytes.len()>0 ==> len>0, scratch.len()==old(scratch).len(),
            output@==old(output)@, bpe_neighbors::valid(cache,scratch@.take(len as int)),
            reduced(initial(bytes@))==reduced(scratch@.take(len as int)),
            len<=rounds+1 || best(scratch@.take(len as int),(len-1) as nat) is None,
        decreases rounds,
    {
        let ghost current=scratch@.take(len as int);
        let (rank,at,token)=bpe_neighbors::choose(cache,len,Ghost(current));
        let apply=rank<u32::MAX;
        let selected=pick(apply,at,0);
        bpe_neighbors::update(cache,scratch,len,selected,token,apply);
        bpe_neighbors::compact(scratch,len,selected,token,apply);
        proof {
            reveal(reduced);
            if apply {
                assert(best(current,(len-1) as nat) is Some);
                assert(scratch@.take(len-1)==merged(current,at as int,token));
            }
        }
        len-=apply as usize;
        rounds-=1;
    }
""" + body[stop:]
        # Each merge changes only the left and right neighbors of its result.
        signature = body[:body.index("\n{")].replace("    ensures", "    requires bytes.len()<=261,\n    ensures")
        wrapper = signature + """
{
    let mut cache=[(0u32,0u32);261];
    let result=run(bytes,scratch,output,&mut cache);
    bpe_neighbors::clear(&mut cache);
    result
}
"""
        body = body.replace("pub fn bpe(bytes: &[u8], scratch: &mut [u32], output: &mut [u32])",
            "fn run(bytes: &[u8], scratch: &mut [u32], output: &mut [u32], cache:&mut bpe_neighbors::Cache)")
        body = body.replace("    ensures", "    requires bytes.len()<=261,\n    ensures",1)
        start = body.index("    if output.len() < len")
        stop = body.index("    Ok(len)",start)
        body = body[:start] + """    bpe_neighbors::write_result(scratch,len,output);
    if output.len()<len {return Err(TokenizerError::OutputTooSmall);}
""" + body[stop:]
        body = wrapper + body
        (src / "bounded_bpe.rs").write_text("""//! BPE driver instantiated from the enrolled implementation.
use crate::tokenizer::TokenizerError;
use super::super::category_cache::fixed_piece::pick;
#[cfg(verus_keep_ghost)]
use crate::tokenizer::verified_bpe::*;
use vstd::prelude::*;
#[path="bpe_tables.rs"] mod bpe_tables;
#[path="bpe_neighbors.rs"] mod bpe_neighbors;
verus! {
broadcast use vstd::seq_lib::group_seq_properties;
""" + body)
    if bpe_tables:
        for filename in ("bpe_tables.rs", "bpe_neighbors.rs"):
            shutil.copyfile(here / filename, src / filename)
        text = driver.read_text().replace(",verified_bpe::bpe}", "}").replace("rlimit(25)", "rlimit(100)")
        text = text.replace("requires zero_words(old(output)@),", "requires input.len()<=261, zero_words(old(output)@),")
        text = text.replace("invariant position<=input.len(),", "invariant input.len()<=261, position<=input.len(),")
        driver.write_text(text +
            '\n#[path="bounded_bpe.rs"] mod bounded_bpe;\nuse bounded_bpe::bpe;\n')

    if record_bpe:
        shutil.copyfile(here / "record_bpe.rs", src / "bounded_bpe.rs")
        s = driver.read_text().replace('mod bounded_bpe;', 'pub(crate) mod bounded_bpe;')
        args = "rows:&bounded_bpe::Rows,cache:&mut bounded_bpe::Cache,left:&mut usize,"
        s = s.replace("fn encode_plain(input:", "fn encode_plain(" + args + "off:usize,input:")
        s = s.replace("fn encode(slots:", "fn encode(" + args + "slots:")
        s = s.replace("requires input.len()<=261, zero_words", """requires off+input.len()<=261,
        bounded_bpe::covers(rows,off as int,input.spec_bytes()), *old(left)+1>=input.len(), zero_words""")
        s = s.replace("ensures final(output).len()==old(output).len(),final(scratch)", """ensures *final(left)<=*old(left), *final(left)+input.len().saturating_sub(1)>=*old(left),
        final(output).len()==old(output).len(),final(scratch)""",1)
        s = s.replace("invariant input.len()<=261, position<=input.len(),", """invariant off+input.len()<=261,
            bounded_bpe::covers(rows,off as int,input.spec_bytes()),*left<=*old(left),
            *left+position.saturating_sub(1)>=*old(left), *old(left)+1>=input.len(),position<=input.len(),""")
        s = s.replace("let added=bpe(&remaining_bytes[..n],scratch,tail)?;", """proof {
            assert(input.spec_bytes().subrange(position as int,position+n) =~= remaining_bytes@.take(n as int));
            bounded_bpe::subregion(rows,off as int,input.spec_bytes(),position as int,position+n);
        }
        let added=bpe(&remaining_bytes[..n],scratch,tail,rows,off+position,cache,left)?;""")
        s = s.replace("requires input.len()<=261,\n", """requires input.len()<=261,
        bounded_bpe::covers(rows,0,input.spec_bytes()), *old(left)+1>=input.len(),
""")
        s = s.replace("invariant input.len()<=261, index<=261,", """invariant input.len()<=261, index<=261,
            bounded_bpe::covers(rows,0,input.spec_bytes()), *old(left)+1>=input.len(),
            *left+position.saturating_sub(1)>=*old(left),""")
        s = s.replace("let added=match encode_plain(plain,scratch,tail)", """proof {
                assert(input.spec_bytes().subrange(position as int,position+end) =~= plain.spec_bytes());
                bounded_bpe::subregion(rows,0,input.spec_bytes(),position as int,position+end);
            }
            let added=match encode_plain(rows,cache,left,position,plain,scratch,tail)""")
        driver.write_text(s)
        s = emission.read_text()
        a, encoder = s.split("fn encode_composed(", 1)
        encoder = encoder.replace("let len=fixed_normalized_bytes::bounded(chars,count,bytes)?;", """let emission=fixed_normalized_bytes::bounded(chars,count,bytes);
    let len=match emission {Ok(n)=>n,Err(_)=>0};""")
        encoder = encoder.replace("    result\n}", "    match emission {Err(e)=>Err(e),Ok(_)=>result}\n}")
        emission.write_text((a + "fn encode_composed(" + encoder).replace(
            "let result=super::byte_tokenizer::encode(&slots,view,output,chars);", """let mut prepared=[super::byte_tokenizer::bounded_bpe::EMPTY;261];
    let mut cache=[(0u32,0u32);261];
    let mut left=260usize;
    super::byte_tokenizer::bounded_bpe::prepare(bytes,&mut prepared);
    proof {
        assert(bytes@.subrange(0,len as int) =~= view.spec_bytes());
        super::byte_tokenizer::bounded_bpe::subregion(&prepared,0,bytes@,0,len as int);
    }
    let result=super::byte_tokenizer::encode(&prepared,&mut cache,&mut left,&slots,view,output,chars);
    super::byte_tokenizer::bounded_bpe::finish(chars,&mut cache,&mut left);
    super::byte_tokenizer::bounded_bpe::clear(&mut prepared,&mut cache);"""))

    if fixed_initialization:
        install_initialization(src)
    if paired_bpe:
        install_pairs(src)
    if piece_budget:
        install_piece_budget(src)
    if full_output:
        install_full_output_bpe(src)
    if record_merges:
        install_record_merges(src, ordered_packing, fixed_position_packing)


def change(path, edits):
    s = path.read_text()
    for old, new, count in edits:
        if s.count(old) != count:
            raise ValueError(f"unexpected BPE staging site in {path.name}: {old}")
        s = s.replace(old, new)
    path.write_text(s)


def install_initialization(src):
    """Carry one 261-byte initialization budget across all plain pieces."""

    shutil.copyfile(Path(__file__).with_name("bpe_initialization.rs"), src / "bpe_initialization.rs")
    change(src / "bounded_bpe.rs", [
        ("verus! {", '#[path="bpe_initialization.rs"] mod initialization;\npub(crate) use initialization::drain;\nverus! {', 1),
        ("off:usize,cache:&mut Cache,left:&mut usize)", "off:usize,cache:&mut Cache,left:&mut usize,budget:&mut usize)", 1),
        ("*old(left)+1>=bytes.len(),", "*old(left)+1>=bytes.len(), *old(budget)>=bytes.len(),", 1),
        ("*final(left)==if bytes.len()", "*final(budget)==if old(scratch).len()<bytes.len() {*old(budget) as int} else {*old(budget)-bytes.len()},\n        *final(left)==if bytes.len()", 1),
        ("invariant i<=len==bytes.len()", "invariant *budget+i==*old(budget), *old(budget)>=len, i<=len==bytes.len()", 1),
        ("let r=gather(rows,off+i);\n        scratch[i]=r.byte_token;\n        cache[i]=(r.rank,r.token);",
         "initialization::initialize(rows,off+i,i,scratch,cache,budget);", 1),
    ])
    change(src / "byte_tokenizer.rs", [
        ("left:&mut usize,", "left:&mut usize,budget:&mut usize,", 2),
        ("*old(left)+1>=input.len(), zero_words", "*old(budget)>=input.len(), *old(left)+1>=input.len(), zero_words", 1),
        ("*old(left)+1>=input.len(),\n        segment_schedule::describes",
         "*old(budget)>=input.len(), *old(left)+1>=input.len(),\n        segment_schedule::describes", 1),
        ("ensures *final(left)<=", "ensures *final(budget)<=*old(budget), *final(budget)+input.len()>=*old(budget), *final(left)<=", 1),
        ("*left+position.saturating_sub(1)>=*old(left)", "*old(budget)>=input.len(), *budget+position>=*old(budget), *budget<=*old(budget), *left+position.saturating_sub(1)>=*old(left)", 2),
        ("cache,left)?", "cache,left,budget)?", 1),
        ("encode_plain(rows,cache,left,position", "encode_plain(rows,cache,left,budget,position", 1),
    ])
    change(src / "byte_emission.rs", [
        ("let mut left=260usize;", "let mut left=260usize;\n    let mut budget=261usize;", 1),
        ("&mut left,&slots", "&mut left,&mut budget,&slots", 1),
        ("super::byte_tokenizer::bounded_bpe::finish(chars", "super::byte_tokenizer::bounded_bpe::drain(&prepared,chars,&mut cache,&mut budget);\n    super::byte_tokenizer::bounded_bpe::finish(chars", 1),
    ])

def install_pairs(src):
    """Every charged initialization or merge runs one complete pair."""
    shutil.copyfile(Path(__file__).with_name("paired_bpe.rs"), src / "paired_bpe.rs")
    change(src / "bounded_bpe.rs", [
        ('pub(crate) use initialization::drain;', 'pub(crate) use initialization::drain;\n#[path="paired_bpe.rs"] mod paired;', 1),
        ('None=>n==len && final(scratch)@==old(scratch)@,',
         'None=>n==len && final(scratch)@==old(scratch)@ && final(cache)@==old(cache)@,', 1),
        ('initialization::initialize(rows,off+i,i,scratch,cache,budget);',
         'paired::cycle(rows,off+i,i,scratch,cache,1);\n        *budget-=1;', 1),
        ('len=step(scratch,cache,len,left);','len=paired::cycle(rows,0,261,scratch,cache,len);\n        *left-=1;', 1),
        ('fn finish(scratch:', 'fn finish(rows:&Rows,scratch:', 1),
        ('let _=step(scratch,cache,1,left);', 'let _=paired::cycle(rows,0,261,scratch,cache,1);\n        *left-=1;', 1),
    ])
    change(src / "bpe_initialization.rs", [
        ('ensures *final(budget)==0,', 'requires old(scratch).len()>0,\n    ensures *final(budget)==0,', 1),
        ('invariant scratch@==old(scratch)@,cache@==old(cache)@,',
         'invariant scratch.len()>0,scratch@==old(scratch)@,cache@==old(cache)@,', 1),
        ('initialize(rows,0,261,scratch,cache,budget);',
         'super::paired::cycle(rows,0,261,scratch,cache,1);\n        *budget-=1;', 1),
    ])
    change(src / "byte_emission.rs", [('bounded_bpe::finish(chars','bounded_bpe::finish(&prepared,chars',1)])


def install_piece_budget(src):
    """Charge each piece traversal and drain its record budget on every return."""
    change(src / "fixed_piece.rs", [
        ("fn length(t:Full)->(out:usize)", "fn charged_length(t:Full,credits:&mut usize)->(out:usize)", 1),
        ("requires t.spec_bytes().len()>0,", "requires *old(credits)>0,", 1),
        ("ensures 0<out<=t.spec_bytes().len(),out==piece_model(t.spec_bytes()),\n        is_char_boundary(t.spec_bytes(),out as int),",
         "ensures *final(credits)+1==*old(credits), t.spec_bytes().len()>0 ==>\n"
         "        (0<out<=t.spec_bytes().len() && out==piece_model(t.spec_bytes()) && is_char_boundary(t.spec_bytes(),out as int)),", 1),
        ("let a=t.head();", """*credits-=1;
    let a=t.at(0);
    proof {
        if n>0 {
            use_type_invariant(&t);use_type_invariant(&t.inner);
            decode_utf8_first_scalar(t.spec_bytes()); t.row_at(0);
            assert(t@.take(0) =~= Seq::<char>::empty());
        }
    }""", 1),
        ("prefix_properties(t@,1);prefix_next(t@,0);", "if n>0 {prefix_properties(t@,1);prefix_next(t@,0);}", 1),
        ("let start=((a.cp!=13)", "let start=((n>0)&(a.cp!=13)", 1),
        ("    pick(two,aw+bw,pick(three,3,ordinary))\n}", """    pick(two,aw+bw,pick(three,3,ordinary))
}

pub(crate) fn length(t:Full)->(out:usize)
    requires t.spec_bytes().len()>0,
    ensures 0<out<=t.spec_bytes().len(),out==piece_model(t.spec_bytes()),
        is_char_boundary(t.spec_bytes(),out as int),
{
    let mut credit=1usize;
    charged_length(t,&mut credit)
}

#[inline(never)]
pub(crate) fn drain(t:Full,credits:&mut usize)
    ensures *final(credits)==0,
{
    while *credits>0 decreases *credits,
    {
        core::hint::black_box(charged_length(t,credits));
    }
}""", 1),
    ])
    change(src / "byte_tokenizer.rs", [
        ("budget:&mut usize,", "budget:&mut usize,credits:&mut usize,", 2),
        ("*old(budget)>=input.len(),", "*old(credits)>=input.len(), *old(budget)>=input.len(),", 4),
        ("*budget+position>=*old(budget)", "*credits+position>=*old(credits), *credits<=*old(credits), *budget+position>=*old(budget)", 2),
        ("ensures *final(budget)", "ensures *final(credits)<=*old(credits), *final(credits)+input.len()>=*old(credits), *final(budget)", 1),
        ("let n=piece_len(remaining);", "let n=super::category_cache::fixed_piece::charged_length(remaining,credits);", 1),
        ("encode_plain(rows,cache,left,budget,position", "encode_plain(rows,cache,left,budget,credits,position", 1),
    ])
    change(src / "byte_emission.rs", [
        ("let mut budget=261usize;", "let mut budget=261usize;\n    let mut credits=261usize;", 1),
        ("&mut budget,&slots", "&mut budget,&mut credits,&slots", 1),
        ("    super::byte_tokenizer::bounded_bpe::drain", "    super::category_cache::fixed_piece::drain(view,&mut credits);\n    super::byte_tokenizer::bounded_bpe::drain", 1),
    ])


def install_full_output_bpe(src):
    """Instantiate the existing reduction with an output cursor on the complete array."""
    shutil.copyfile(Path(__file__).with_name("fixed_token_copy.rs"), src / "fixed_token_copy.rs")
    path = src / "bounded_bpe.rs"
    text = path.read_text()
    begin = text.index("pub(super) fn bpe(bytes:")
    end = text.index("\n#[inline(never)]", begin)
    body = text[text.index("    let mut len=bytes.len();", begin):text.index("    bpe_neighbors::write_result", begin)]
    body = body.replace("output@==old(output)@,", "")
    header = """pub(super) fn bpe_at(bytes:&[u8],scratch:&mut[u32;261],output:&mut[u32;261],used:usize,rows:&Rows,
    off:usize,cache:&mut Cache,left:&mut usize,budget:&mut usize,copies:&mut usize)
    ->(result:Result<usize,TokenizerError>)
    requires covers(rows,off as int,bytes@),bytes.len()<=261,off+bytes.len()<=261,used<=261,
        *old(left)+1>=bytes.len(), *old(budget)>=bytes.len(), *old(copies)+used==261,
    ensures *final(budget)+bytes.len()==*old(budget),
        *final(left)==if bytes.len()==0 {*old(left) as int} else {*old(left)+1-bytes.len()},
        match result {
            Ok(n)=>n<=bytes.len() && used+n<=261 && *final(copies)+n==*old(copies) &&
                bpe_model(bytes@,261,(261-used) as nat)==Ok(final(output)@.subrange(used as int,used+n)) &&
                final(output)@.take(used as int)==old(output)@.take(used as int) &&
                final(output)@.skip(used+n)==old(output)@.skip(used+n),
            Err(e)=>bpe_model(bytes@,261,(261-used) as nat)==Err(e) &&
                final(output)@==old(output)@ && *final(copies)==*old(copies),
        },
{
"""
    tail = """    let fits=fixed_token_copy::append(scratch,len,output,used,copies);
    proof {
        if fits {
            assert(output@.subrange(used as int,used+len) =~= scratch@.take(len as int));
            assert(output@.take(used as int) =~= old(output)@.take(used as int));
            assert(output@.skip(used+len) =~= old(output)@.skip(used+len));
        } else {assert(output@ =~= old(output)@);}
    }
    if fits {Ok(len)} else {Err(TokenizerError::OutputTooSmall)}
}
"""
    path.write_text(text[:end] + header + body + tail + text[end:] + '\n#[path="fixed_token_copy.rs"] pub(crate) mod fixed_token_copy;\n')
    install_full_output_driver(src)


def install_full_output_driver(src):
    path = src / "byte_tokenizer.rs"
    text = path.read_text()
    plain = between(text, "fn encode_plain(", "#[verifier::rlimit(100)]")
    outer = between(text, "#[verifier::rlimit(100)]", '\n}\n\n#[path="fixed_added.rs"]')
    # Reuse the piece cursor and added-token model. The specialized plain
    # encoder maintains an absolute output cursor with a fixed prefix.
    plain = plain.replace("fn encode_plain(", "fn plain_at(base:usize,copies:&mut usize,")
    plain = plain.replace("requires off+", "requires base<=261,*old(copies)+base==261,off+")
    plain = plain.replace("zero_words(old(output)@)", "zero_words(old(output)@.skip(base as int))")
    plain = plain.replace("Ok(n)=> n<=final(output).len()", "Ok(n)=>base+n<=261 && *final(copies)+base+n==261 && final(output)@.take(base as int)==old(output)@.take(base as int)")
    plain = plain.replace("old(output).len() as nat", "(261-base) as nat")
    plain = plain.replace("output.len() as nat", "(261-base) as nat")
    plain = plain.replace("final(output)@.take(n as int)", "final(output)@.subrange(base as int,base+n)")
    plain = plain.replace("final(output)@.skip(n as int)", "final(output)@.skip(base+n)")
    plain = plain.replace("let mut used=0usize;", "let mut used=base;")
    plain = plain.replace("used<=output.len()", "base<=used<=output.len(), *copies+used==261, output@.take(base as int)==old(output)@.take(base as int)")
    plain = plain.replace("output@.take(used as int)", "output@.subrange(base as int,used as int)")
    plain = plain.replace("let added=bpe(&remaining_bytes[..n],scratch,tail,rows,off+position,cache,left,budget)?;",
        "let added=bounded_bpe::bpe_at(&remaining_bytes[..n],scratch,output,used,rows,off+position,cache,left,budget,copies)?;")
    plain = plain.replace("let ghost prior_used=used;", "let ghost prior_used=used; let ghost prior_output=output@;")
    plain = plain.replace("used+=added;", """proof {
            assert(output@.take(used as int)==prior_output.take(used as int));
            assert(output@.subrange(base as int,used as int) =~= prior_prefix) by {
                assert forall|j:int| base<=j<used implies #[trigger] output@[j]==prior_output[j] by {
                    assert(output@.take(used as int)[j]==output@[j]);
                    assert(prior_output.take(used as int)[j]==prior_output[j]);
                }
            }
            assert(output@.take(base as int) =~= old(output)@.take(base as int));
        }
        used+=added;""")
    plain = plain.replace("Ok(used)", "Ok(used-base)")
    outer = outer.replace("fn encode(", "fn encode_at(copies:&mut usize,")
    outer = outer.replace("requires input.len()<=261,", "requires *old(copies)==261,input.len()<=261,")
    outer = outer.replace("invariant input.len()<=261", "invariant *copies+used==261,input.len()<=261")
    outer = outer.replace("output[used] = id;", "bounded_bpe::fixed_token_copy::transfer(scratch,261,id,output,used,copies);")
    outer = outer.replace("encode_plain(rows,cache,left,budget,credits,position,plain,scratch,tail)",
        "plain_at(used,copies,rows,cache,left,budget,credits,position,plain,scratch,output)")
    fixed = (plain + outer).replace("&mut[u32]", "&mut[u32;261]")
    fixed = fixed.replace("let tail=&mut output[used..];", "")
    fixed = fixed.replace("tail@.take(added as int)", "output@.subrange(used as int,used+added)")
    fixed = fixed.replace("tail.len() as nat", "(261-used) as nat")
    path.write_text(text.replace("#[verifier::rlimit(100)]", "#[verifier::rlimit(250)]").replace('\n}\n\n#[path="fixed_added.rs"]', '\n'+fixed+'\n}\n\n#[path="fixed_added.rs"]'))
    call = "super::byte_tokenizer::encode(&prepared,&mut cache,&mut left,&mut budget,&mut credits,&slots,view,output,chars)"
    branch = """if chars.len()==261 && output.len()==261 {
        let mut work=[0u32;261];
        let mut words=[0u32;261];
        work.copy_from_slice(chars);
        let mut copies=261usize;
        let result=super::byte_tokenizer::encode_at(&mut copies,&prepared,&mut cache,&mut left,&mut budget,&mut credits,&slots,view,&mut words,&mut work);
        super::byte_tokenizer::bounded_bpe::fixed_token_copy::finish(&work,&mut words,&mut copies);
        output.copy_from_slice(&words);
        chars.copy_from_slice(&work);
        work=[0u32;261];words=[0u32;261];
        core::hint::black_box((&work,&words));
        result
    } else {""" + call + "}"
    change(src / "byte_emission.rs", [(call, branch, 1)])


def install_record_merges(src, ordered_packing, fixed_position_packing):
    here = Path(__file__).resolve().parent
    model = (here / "record_piece_merges.rs").read_text().replace("use confined_inference::tokenizer", "use crate::tokenizer")
    (src / "record_piece_merges.rs").write_text(model)
    shutil.copyfile(here / "record_segmenter.rs", src / "record_segmenter.rs")
    change(src / "bounded_bpe.rs", [('mod bpe_tables;', 'pub(super) mod bpe_tables;', 1)])
    change(src / "bpe_tables.rs", [('pub(super) fn', 'pub(crate) fn', 2)])
    with (src / "byte_tokenizer.rs").open("a") as driver:
        driver.write('#[path="record_piece_merges.rs"] pub(crate) mod record_piece_merges;\n')
        driver.write('#[path="record_segmenter.rs"] pub(crate) mod record_segmenter;\n')
    point = "super::byte_tokenizer::added_positions::clear(&mut markers);"
    change(src / "byte_emission.rs", [(point,point + """
    if chars.len()==261 && output.len()==261 {
        let n=super::byte_tokenizer::record_segmenter::encode(bytes,view,&slots,output);
        super::byte_tokenizer::segment_schedule::clear(&mut slots);
        super::category_cache::clear(&mut rows);
        return match emission {Err(e)=>Err(e),Ok(_)=>Ok(n)};
    }""",1)])
    if ordered_packing:
        module = "fixed_record_pack" if fixed_position_packing else "ordered_record_pack"
        shutil.copyfile(here / (module + ".rs"), src / (module + ".rs"))
        with (src / "record_segmenter.rs").open("a") as segmenter:
            segmenter.write(f'#[path="{module}.rs"] mod ordered_pack;\n')
        change(src / "record_segmenter.rs", [('    pack(raw,view,schedule,&mut slots);',
                                              '    ordered_pack::pack(raw,view,schedule,&mut slots);',1)])
