#![cfg(feature = "tokenizer")]

use confined_inference::tokenizer::{self, TextDecoder, TokenizerError};

fn encoded(text: &str) -> Vec<u32> {
    let cap = tokenizer::scratch_capacity(text.len()).unwrap();
    let mut output = vec![u32::MAX; cap];
    let mut scratch = vec![u32::MAX; cap];
    let mut normalized = vec![0xff; cap];
    let used = tokenizer::encode(text, &mut output, &mut scratch, &mut normalized).unwrap();
    assert!(scratch.iter().all(|&x| x == 0));
    assert!(normalized.iter().all(|&x| x == 0));
    assert!(output[used..].iter().all(|&x| x == 0));
    output.truncate(used);
    output
}

#[test]
fn reference_golden_tokens_and_nfc() {
    for (text, expected) in [
        ("Hello, world!", vec![9707, 11, 1879, 0]),
        ("café", vec![924, 58858]),
        ("e\u{301}", vec![963]),
        ("你好", vec![108386]),
        ("🙂", vec![145080]),
        ("<|im_end|>", vec![151645]),
        ("<think>", vec![151667]),
        ("", vec![]),
    ] {
        assert_eq!(encoded(text), expected, "{text}");
    }
    assert_eq!(encoded("각"), encoded("각"));
    assert_eq!(encoded("a\u{327}\u{301}"), encoded("á\u{327}"));
    assert_eq!(
        encoded("a\u{345}\u{334}\u{301}"),
        encoded("á\u{334}\u{345}")
    );
}

#[test]
fn failures_clear_every_designated_buffer() {
    let mut out = [99; 3];
    let mut work = [99; 100];
    let mut norm = [99; 100];
    assert_eq!(
        tokenizer::encode("Hello, world!", &mut out, &mut work, &mut norm),
        Err(TokenizerError::OutputTooSmall)
    );
    assert!(out.iter().all(|&x| x == 0));
    assert!(work.iter().all(|&x| x == 0));
    assert!(norm.iter().all(|&x| x == 0));
    assert_eq!(
        tokenizer::encode("é", &mut out, &mut [], &mut norm),
        Err(TokenizerError::ScratchTooSmall)
    );
    assert_eq!(
        tokenizer::encode("é", &mut out, &mut work, &mut []),
        Err(TokenizerError::NormalizationTooSmall)
    );
    assert_eq!(
        tokenizer::scratch_capacity(usize::MAX),
        Err(TokenizerError::SizeOverflow)
    );
}

#[test]
fn all_added_tokens_roundtrip_and_special_policy() {
    for id in tokenizer::BASE_VOCABULARY..tokenizer::VOCABULARY {
        let text = core::str::from_utf8(tokenizer::token_bytes(id).unwrap()).unwrap();
        assert_eq!(encoded(text), [id]);
        let mut output = [0; 100];
        let n = tokenizer::decode(&[id], &mut output, false).unwrap();
        assert_eq!(&output[..n], text.as_bytes());
        let n = tokenizer::decode(&[id], &mut output, true).unwrap();
        if tokenizer::is_special(id) {
            assert_eq!(n, 0)
        } else {
            assert_eq!(&output[..n], text.as_bytes())
        }
    }
    let mut output = [99; 100];
    assert_eq!(
        tokenizer::decode(&[9707, 151669], &mut output, false),
        Err(TokenizerError::InvalidToken)
    );
    assert!(output.iter().all(|&x| x == 0));
}

#[test]
fn incremental_decode_matches_complete_sequence() {
    // Individual Unicode scalars can span several token boundaries.
    let ids = encoded("Rare: 𐀀𐀁𩸽🙂 Z\n");
    let mut full = [0; 500];
    let full_len = tokenizer::decode(&ids, &mut full, false).unwrap();
    let mut incremental = Vec::new();
    let mut decoder = TextDecoder::new();
    for id in ids {
        let mut chunk = [0; 500];
        let n = decoder.push(id, &mut chunk, false).unwrap();
        core::str::from_utf8(&chunk[..n]).unwrap();
        incremental.extend_from_slice(&chunk[..n]);
    }
    let mut tail = [0; 4];
    let n = decoder.finish(&mut tail).unwrap();
    incremental.extend_from_slice(&tail[..n]);
    assert_eq!(incremental, &full[..full_len]);
}

#[test]
fn partial_and_malformed_utf8_match_lossy_decoding() {
    let find_byte = |byte: u8| {
        (0..256)
            .find(|&id| tokenizer::token_bytes(id).unwrap() == [byte])
            .unwrap()
    };
    for bytes in [
        &[0xf0, 0x9f][..],
        &[0xc0, 0x80],
        &[0xed, 0xa0, 0x80],
        &[0xe2, b'a', 0xa1],
        &[0xf4, 0x8f, 0xbf, 0xbf],
    ] {
        let ids: Vec<_> = bytes.iter().map(|&b| find_byte(b)).collect();
        let mut output = [0; 100];
        let n = tokenizer::decode(&ids, &mut output, false).unwrap();
        assert_eq!(
            core::str::from_utf8(&output[..n]).unwrap(),
            String::from_utf8_lossy(bytes)
        );
    }
    let mut decoder = TextDecoder::new();
    let mut output = [0; 10];
    assert_eq!(decoder.push(find_byte(0xf0), &mut output, false), Ok(0));
    decoder.reset();
    assert_eq!(decoder.finish(&mut output), Ok(0));
}

#[test]
fn decode_capacity_errors_clear_output_and_pending_state() {
    let mut output = [99; 2];
    assert_eq!(
        tokenizer::decode(&[9707], &mut output, false),
        Err(TokenizerError::OutputTooSmall)
    );
    assert_eq!(output, [0; 2]);
    let mut decoder = TextDecoder::new();
    assert_eq!(
        decoder.push(9707, &mut output, false),
        Err(TokenizerError::OutputTooSmall)
    );
    assert_eq!(output, [0; 2]);
    assert_eq!(decoder.finish(&mut output), Ok(0));
}

#[test]
fn single_turn_template_and_bounded_failure() {
    let mut output = [0; 512];
    let n = tokenizer::format_chat(Some("Be brief."), "Hello!", &mut output).unwrap();
    assert_eq!(core::str::from_utf8(&output[..n]).unwrap(),"<|im_start|>system\nBe brief.<|im_end|>\n<|im_start|>user\nHello!<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n");
    let n = tokenizer::format_chat(None, "", &mut output).unwrap();
    assert!(core::str::from_utf8(&output[..n])
        .unwrap()
        .starts_with("<|im_start|>user\n<|im_end|>"));
    let mut small = [99; 20];
    assert_eq!(
        tokenizer::format_chat(None, "Hello!", &mut small),
        Err(TokenizerError::OutputTooSmall)
    );
    assert_eq!(small, [0; 20]);
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 as u32
    }
}

#[test]
fn randomized_malformed_utf8_matches_independent_lossy_oracle() {
    let mut byte_tokens = [0; 256];
    for id in 0..256 {
        let bytes = tokenizer::token_bytes(id).unwrap();
        assert_eq!(bytes.len(), 1);
        byte_tokens[bytes[0] as usize] = id;
    }
    let mut rng = Rng(0x2a13_8bc7_e674_09df);
    for case in 0..512 {
        let len = rng.next() as usize % 80;
        let bytes: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
        let ids: Vec<u32> = bytes.iter().map(|&x| byte_tokens[x as usize]).collect();
        let expected = String::from_utf8_lossy(&bytes).into_owned();
        let mut output = vec![0xff; len * 3 + 4];
        let used = tokenizer::decode(&ids, &mut output, false).unwrap();
        assert_eq!(&output[..used], expected.as_bytes(), "case {case}");
        assert!(output[used..].iter().all(|&x| x == 0));

        let mut stream = TextDecoder::new();
        let mut streamed = Vec::new();
        for &id in &ids {
            let mut chunk = [0xa5; 8];
            let count = stream.push(id, &mut chunk, false).unwrap();
            core::str::from_utf8(&chunk[..count]).unwrap();
            streamed.extend_from_slice(&chunk[..count]);
            assert!(chunk[count..].iter().all(|&x| x == 0));
        }
        let mut tail = [0xa5; 4];
        let count = stream.finish(&mut tail).unwrap();
        streamed.extend_from_slice(&tail[..count]);
        assert_eq!(streamed, expected.as_bytes(), "stream case {case}");

        // Exact, oversized, and undersized buffers exercise the failure path
        // after any partial prefix; no partial decoded text may escape it.
        for capacity in [
            0,
            expected.len().saturating_sub(1),
            expected.len(),
            expected.len() + 1,
        ] {
            let mut bounded = vec![0xa5; capacity];
            let result = tokenizer::decode(&ids, &mut bounded, false);
            if capacity >= expected.len() {
                assert_eq!(result, Ok(expected.len()));
                assert_eq!(&bounded[..expected.len()], expected.as_bytes());
                assert!(bounded[expected.len()..].iter().all(|&x| x == 0));
            } else {
                assert_eq!(result, Err(TokenizerError::OutputTooSmall));
                assert!(bounded.iter().all(|&x| x == 0));
            }
        }
        let mut invalid = ids.clone();
        invalid.push(if case % 2 == 0 {
            tokenizer::VOCABULARY
        } else {
            u32::MAX
        });
        output.fill(0xa5);
        assert_eq!(
            tokenizer::decode(&invalid, &mut output, false),
            Err(TokenizerError::InvalidToken)
        );
        assert!(output.iter().all(|&x| x == 0));
    }
}

#[test]
fn randomized_encode_capacity_failures_ignore_dirty_buffer_history() {
    let mut rng = Rng(0x36cb_b514_ef29_708a);
    let fragments = [
        "abc",
        "123",
        " ",
        "\r\n",
        "\0",
        "日本語",
        "🙂",
        "e\u{301}",
        "a\u{345}\u{334}\u{301}",
        "각",
        "<|im_start|>",
        "<|im_end|>",
    ];
    for case in 0..128 {
        let mut text = String::new();
        for _ in 0..rng.next() % 20 {
            text.push_str(fragments[rng.next() as usize % fragments.len()]);
        }
        let expected = encoded(&text);
        let full = tokenizer::scratch_capacity(text.len()).unwrap();
        for trial in 0..5 {
            let (output_capacity, work_capacity, normalization_capacity) = match trial {
                0 => (expected.len(), full, full),
                1 => (expected.len().saturating_sub(1), full, full),
                2 => (full, rng.next() as usize % (full + 1), full),
                3 => (full, full, rng.next() as usize % (full + 1)),
                _ => (full + 1, full + 1, full + 1),
            };
            let mut clean_output = vec![0; output_capacity];
            let mut clean_work = vec![0; work_capacity];
            let mut clean_normalized = vec![0; normalization_capacity];
            let mut dirty_output: Vec<_> = (0..output_capacity).map(|_| rng.next()).collect();
            let mut dirty_work: Vec<_> = (0..work_capacity).map(|_| rng.next()).collect();
            let mut dirty_normalized: Vec<_> = (0..normalization_capacity)
                .map(|_| rng.next() as u8)
                .collect();
            let clean = tokenizer::encode(
                &text,
                &mut clean_output,
                &mut clean_work,
                &mut clean_normalized,
            );
            let dirty = tokenizer::encode(
                &text,
                &mut dirty_output,
                &mut dirty_work,
                &mut dirty_normalized,
            );
            assert_eq!(dirty, clean, "case {case}, trial {trial}");
            assert_eq!(dirty_output, clean_output);
            assert!(dirty_work.iter().chain(clean_work.iter()).all(|&x| x == 0));
            assert!(dirty_normalized
                .iter()
                .chain(clean_normalized.iter())
                .all(|&x| x == 0));
            match dirty {
                Ok(used) => {
                    assert_eq!(&dirty_output[..used], expected);
                    assert!(dirty_output[used..].iter().all(|&x| x == 0));
                }
                Err(_) => assert!(dirty_output.iter().all(|&x| x == 0)),
            }
        }
    }
}
