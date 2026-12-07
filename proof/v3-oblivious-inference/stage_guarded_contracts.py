"""Attach model contracts to the opt-in fixed-capacity normalization callers."""


def install(src, replace):
    norm = src / 'tokenizer_normalization.rs'
    valid_input = '''used <= 133, vstd::utf8::valid_utf8(template@.take(used as int)),
        decompose_from(vstd::utf8::decode_utf8(template@.take(used as int)), Seq::empty(), 165).is_ok()'''
    for name, extra, post in [
        ('encode_guarded', ''', old(chars).len() >= 165, old(bytes).len() == 261,
        crate::tokenizer::verified_core::zero_words(old(output)@)''', '''
        final(output).len() == old(output).len(),
        match result {
            Ok(n) => n <= final(output).len() &&
                crate::tokenizer::verified_encode::encode_model(template@.take(used as int),
                    old(output)@.len(), old(chars)@.len(), old(bytes)@.len()) == Ok(final(output)@.take(n as int)) &&
                crate::tokenizer::verified_core::zero_words(final(output)@.skip(n as int)),
            Err(e) => crate::tokenizer::verified_encode::encode_model(template@.take(used as int),
                old(output)@.len(), old(chars)@.len(), old(bytes)@.len()) == Err(e),
        }'''),
        ('normalize_guarded', '', '''
        match result {
            Ok(n) => n <= final(bytes).len() &&
                normalize_model(template@.take(used as int), old(chars)@.len(), old(bytes)@.len()) ==
                    Ok(final(bytes)@.take(n as int)),
            Err(e) => normalize_model(template@.take(used as int), old(chars)@.len(), old(bytes)@.len()) == Err(e),
        }'''),
    ]:
        text = norm.read_text()
        start = text.index('pub(super) fn ' + name + '(')
        end = text.index('\n{', start)
        sig = text[start:end]
        replace(norm, sig, sig[:sig.index('->')] + '''-> (result: Result<usize,TokenizerError>)
    requires decomposition_scan::schema(DECOMPOSITIONS@), ''' + valid_input + extra + ''',
    ensures final(chars).len() == old(chars).len(), final(bytes).len() == old(bytes).len(),''' + post + ',')

    emission = src / 'byte_emission.rs'
    old = '''final(chars).len()==old(chars).len(),
        match encode_from(old(chars)@.take(count as int),0,Seq::empty(),261)'''
    replace(emission, old, '''final(chars).len()==old(chars).len(), final(bytes).len()==old(bytes).len(),
        encode_from(old(chars)@.take(count as int),0,Seq::empty(),261) matches Ok(b) ==>
            vstd::utf8::valid_utf8(b),
        match encode_from(old(chars)@.take(count as int),0,Seq::empty(),261)''')

    in_place = src / 'in_place_format.rs'
    replace(in_place, '&&& out.is_ok()==(len<=64 && utf8::valid_utf8(user))',
            '''&&& out.is_ok()==(len<=64 && utf8::valid_utf8(user))
        &&& len>64 ==> out == Err(TokenizerError::OutputTooSmall)
        &&& len<=64 && !utf8::valid_utf8(user) ==> out == Err(TokenizerError::InvalidToken)''')
    prompt = src / 'v3_prompt.rs'
    for name in ('prepare_read', 'prepare_padded_read'):
        text = prompt.read_text()
        start = text.index('pub fn ' + name + '(')
        end = text.index('\n{', start)
        signature = text[start:end]
        replace(prompt, signature, signature[:signature.index('->')] + '''-> (result: Result<usize,TokenizerError>)
    ensures ({
        let expected = read_model(old(template)@,len);
        match result {
            Ok(n) => n <= PREFILL_SLOTS && expected == Ok(final(ids)@.take(n as int)) &&
                tokenizer::verified_core::zero_words(final(ids)@.skip(n as int)),
            Err(e) => expected == Err(e) && tokenizer::verified_core::zero_words(final(ids)@),
        }
    }),''')
    replace(prompt, 'pub fn prepare_padded_read(', '''pub open spec fn read_model(buffer: Seq<u8>, len: usize) -> Result<Seq<u32>,TokenizerError> {
    if len > INPUT_BYTES { Err(TokenizerError::OutputTooSmall) }
    else {
        let user = buffer.subrange(17, 17 + len as int);
        if !vstd::utf8::valid_utf8(user) { Err(TokenizerError::InvalidToken) }
        else { prepared_model(user) }
    }
}

pub fn prepare_padded_read(''')
    replace(prompt, '    rejection_padding::finish(ids,valid,result)', '''    let ghost encoded = ids@;
    let answer = rejection_padding::finish(ids,valid,result);
    proof {
        if valid { assert(ids@ =~= encoded); }
    }
    answer''')
