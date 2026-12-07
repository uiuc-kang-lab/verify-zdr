//! Compile the same view, emitter and token driver used in the staged client.
use confined_inference::tokenizer;
use tokenizer::{TokenizerError,verified_core::word,verified_tables::COMPOSITIONS};
#[cfg(verus_keep_ghost)]
use tokenizer::{verified_core::{pair_search,word_value},verified_normalization::{compose_value,encode_from}};
mod composition_scan;
mod fixed_normalized_bytes;
mod byte_emission;
mod normalized_view;
#[cfg(cache_categories)]
mod category_cache;
#[cfg(all(cache_categories,not(fixed_piece)))]
use category_cache::Cached as CheckedView;
#[cfg(fixed_piece)]
use category_cache::fixed_piece::Full as CheckedView;
mod byte_pieces;
mod byte_tokenizer;

// Capacity cases own all mutable storage. Bound concurrency for full-record
// profiles, where every error case also pays the complete padding cost.
fn capacity_cases(inputs:&[&str], capacities:&[usize], check:fn(&str,usize)) {
    let total=inputs.len()*capacities.len();
    let workers=std::thread::available_parallelism().map_or(1,|n| n.get()).min(16).min(total);
    std::thread::scope(|scope| {
        for worker in 0..workers {
            scope.spawn(move || {
                for i in (worker..total).step_by(workers) {
                    check(inputs[i/capacities.len()],capacities[i%capacities.len()]);
                }
            });
        }
    });
}

fn main() {
    #[cfg(record_bpe)]
    check_record_emission_error();
    #[cfg(segment_schedule)]
    check_segment_returns();
    #[cfg(added_positions)]
    check_added_positions();
    #[cfg(fixed_piece)]
    check_piece_substrings();
    #[cfg(cache_categories)]
    check_cache_edges();
    let corpus = [
        "", "Hello, world!", "'RE've'll'ſ", "Aß ১২৩", "  \r\n\n  ", "a  b!!\n",
        "界😀\0Ω", "A\u{0305}\u{0301}", "\u{1100}\u{1161}\u{11a8}",
        "a<|im_start|>b<|im_end|>", "<|endoftext|><|im_start|>",
    ];
    for s in corpus {
        #[cfg(not(cache_categories))]
        let view=normalized_view::Text::new(s.as_bytes());
        #[cfg(cache_categories)]
        let mut rows=[category_cache::EMPTY;261];
        #[cfg(cache_categories)]
        let mut padded=[0xff;261];
        #[cfg(cache_categories)]
        let view={
            padded[..s.len()].copy_from_slice(s.as_bytes());
            CheckedView::build(&padded,s.len(),&mut rows)
        };
        for i in 0..=s.len() {
            assert_eq!(view.is_char_boundary(i),s.is_char_boundary(i));
            if i<s.len() && s.is_char_boundary(i) {
                let suffix=view.split_at(i).1;
                let first=s[i..].chars().next().unwrap();
                assert_eq!(suffix.first(),(first as u32,first.len_utf8()));
                assert_eq!(byte_pieces::length(suffix),tokenizer::verified_pieces::piece_len(&s[i..]));
            }
        }
    }
    // Compare token IDs and capacity errors to the public tokenizer on NFC inputs.
    let capacities:Vec<_>=(0..=20).collect();
    capacity_cases(&["", "界😀\0Ω", "'RE've'll'ſ", "a<|im_start|>b", "!!\r\n a", "é가９"], &capacities, |s,cap| {
        let mut original=[0;20];
        let mut actual=[0;20];
        let mut chars=[u32::MAX;165];
        for (slot,c) in chars.iter_mut().zip(s.chars()) { *slot=c as u32; }
        let mut bytes=[0xa5;261];
        let reference=tokenizer::encode(s,&mut original[..cap],&mut [0;165],&mut [0;261]);
        let result=byte_emission::encode_composed(&mut chars,s.chars().count(),&mut bytes,&mut actual[..cap]);
        assert_eq!(result,reference);
        if result.is_ok() { assert_eq!(actual,original); }
    });
    println!("byte boundaries, piece lengths, tokens and capacity errors matched the string tokenizer");
}

#[cfg(cache_categories)]
fn check_cache_edges() {
    use tokenizer::{verified_core::in_ranges,verified_tables::{LETTERS,NUMBERS,SPACES}};
    fn check(s:&str) {
        let mut bytes=[0x80;261];
        bytes[..s.len()].copy_from_slice(s.as_bytes());
        let mut rows=[category_cache::EMPTY;261];
        let view=CheckedView::build(&bytes,s.len(),&mut rows);
        for (offset,c) in s.char_indices() {
            let end=offset+c.len_utf8();
            let one=view.split_at(end).0.split_at(offset).1;
            assert_eq!(one.first(),(c as u32,c.len_utf8()));
            let row=one.head();
            assert_eq!(row.letter,in_ranges(LETTERS,c));
            assert_eq!(row.number,in_ranges(NUMBERS,c));
            assert_eq!(row.space,in_ranges(SPACES,c));
        }
    }
    let mut batch=String::new();
    for table in [LETTERS.as_slice(),NUMBERS.as_slice(),SPACES.as_slice()] {
        for endpoint in table.chunks_exact(4) {
            let cp=u32::from_le_bytes(endpoint.try_into().unwrap());
            for value in [cp.saturating_sub(1),cp,cp+1] {
                if let Some(c)=char::from_u32(value) {
                    if batch.len()+c.len_utf8()>261 {check(&batch);batch.clear();}
                    batch.push(c);
                }
            }
        }
    }
    check(&batch);
    for c in ['\0','ß','界','😀'] {
        check(&("a".repeat(261-c.len_utf8())+&c.to_string()));
    }
}

#[cfg(fixed_piece)]
fn check_piece_substrings() {
    for s in [" ".repeat(260)+"A", "!".repeat(259)+"\r\n", "x".repeat(257)+"😀"] {
        let bytes: &[u8;261]=s.as_bytes().try_into().unwrap();
        let mut rows=[category_cache::EMPTY;261];
        let view=CheckedView::build(bytes,261,&mut rows);
        for i in 0..261 {
            if s.is_char_boundary(i) {
                assert_eq!(byte_pieces::length(view.split_at(i).1),tokenizer::verified_pieces::piece_len(&s[i..]));
            }
        }
    }
    for text in ["'ſ's'RE'll've'T'D'm", "ab !!\n\r\n  x９\0界", " \t \r  \n  ",
                 "😀Ω\u{0301} ১২৩", "  leading and trailing  "] {
        // Vary physical offset independently of the selected text.
        for prefix in ["", "XX😀"] {
            let combined=prefix.to_owned()+text;
            let mut bytes=[0x80;261];
            bytes[..combined.len()].copy_from_slice(combined.as_bytes());
            let mut rows=[category_cache::EMPTY;261];
            let view=CheckedView::build(&bytes,combined.len(),&mut rows);
            let boundaries:Vec<_>=text.char_indices().map(|(i,_)|i).chain([text.len()]).collect();
            for (index,&a) in boundaries.iter().enumerate() {
                for &b in &boundaries[index+1..] {
                    let selected=view.split_at(prefix.len()+b).0.split_at(prefix.len()+a).1;
                    assert_eq!(byte_pieces::length(selected),tokenizer::verified_pieces::piece_len(&text[a..b]));
                }
            }
        }
    }
}

#[cfg(added_positions)]
fn check_added_positions() {
    use tokenizer::{BASE_VOCABULARY, VOCABULARY, verified_tables::token_bytes};
    let tokens: Vec<_> = (BASE_VOCABULARY..VOCABULARY)
        .map(|id| (id, token_bytes(id).unwrap())).collect();
    let token = b"<|im_end|>";
    // Exercise every offset, including truncation at the last physical byte.
    for offset in 0..=261 {
        let mut raw = [b'a';261];
        let copied = token.len().min(261-offset);
        raw[offset..offset+copied].copy_from_slice(&token[..copied]);
        for len in [offset, 261] {
            let mut rows = [(u32::MAX,usize::MAX);261];
            byte_tokenizer::added_positions::fill(&raw,len,&mut rows);
            for (i,row) in rows.iter().enumerate() {
                let suffix = raw.get(i..len).unwrap_or_default();
                let expected = tokens.iter().find(|(_,t)| suffix.starts_with(t))
                    .map(|(id,t)| (*id,t.len())).unwrap_or((0,0));
                assert_eq!(*row,expected,"offset={offset} len={len} i={i}");
            }
            byte_tokenizer::added_positions::clear(&mut rows);
            assert!(rows.iter().all(|row| *row==(0,0)));
        }
    }
}

#[cfg(segment_schedule)]
fn check_segment_returns() {
    // End the last added token exactly at byte 261. The second input puts
    // the capacity failure in a plain segment following two added tokens.
    let full = "界".repeat(83) + "ab<|im_end|>";
    assert_eq!(full.len(),261);
    capacity_cases(&[full.as_str(), "<|im_end|><|im_start|>界😀", "<|im_end|>"], &[0,1,2,83,84,85,261], |text,capacity| {
        let mut expected = vec![0;capacity];
        let mut actual = vec![0;capacity];
        let mut chars = [0u32;165];
        for (slot,c) in chars.iter_mut().zip(text.chars()) { *slot=c as u32; }
        let reference = tokenizer::encode(text,&mut expected,&mut [0;165],&mut [0;261]);
        let result = byte_emission::encode_composed(&mut chars,text.chars().count(),
            &mut [0xa5;261],&mut actual);
        assert_eq!(result,reference);
        if result.is_ok() {assert_eq!(actual,expected);}
    });
}

#[cfg(record_bpe)]
fn check_record_emission_error() {
    let text="😀".repeat(66);
    let mut chars=[0u32;165];
    chars[..66].fill('😀' as u32);
    let mut output=[0u32;32];
    let mut reference=[0u32;32];
    let expected=tokenizer::encode(&text,&mut reference,&mut [0;165],&mut [0;261]);
    assert!(expected.is_err());
    let result=byte_emission::encode_composed(&mut chars,66,&mut [0xa5;261],&mut output);
    assert_eq!(result,expected);
    assert_eq!(output,reference);
}
