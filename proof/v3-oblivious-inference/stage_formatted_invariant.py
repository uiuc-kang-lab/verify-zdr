"""Expose the admitted UTF-8 bytes carried by a canonical Formatted view."""


def install(src, replace):
    template = src / "formatted_template.rs"
    in_place = src / "in_place_format.rs"
    replace(template, "    pub(crate) fn parts(", """
    // The two constructors both retain the user's exact bytes between the fixed literals.
    pub(crate) closed spec fn user(&self) -> Seq<u8> {
        self.content().subrange(17, self.size() as int - 52)
    }

    #[verifier::type_invariant]
    spec fn valid(&self) -> bool {
        &&& self.size() <= 133
        &&& self.user().len() <= 64
        &&& utf8::valid_utf8(self.user())
        &&& self.content() == tokenizer::format_bytes(None, self.user())
        &&& utf8::valid_utf8(self.content())
    }

    pub(crate) fn parts(""")
    replace(template, "    { (self.buffer,self.used) }", """
            out.1 <= 133, utf8::valid_utf8(out.0@.take(out.1 as int)),
            self.user().len() <= 64, utf8::valid_utf8(self.user()),
            out.0@.take(out.1 as int) == tokenizer::format_bytes(None, self.user()),
    {
        proof { use_type_invariant(self); }
        (self.buffer,self.used)
    }""")
    replace(template, "// Evaluated by the proof control", r"""
proof fn ascii_valid(bytes: Seq<u8>)
    requires forall|i:int| 0 <= i < bytes.len() ==> #[trigger] bytes[i] < 128
    ensures utf8::valid_utf8(bytes)
{
    assert(bytes.take(0) =~= Seq::<u8>::empty());
    utf8::partial_valid_utf8_extend_ascii_block(bytes, 0, bytes.len() as int);
    assert(bytes.take(bytes.len() as int) =~= bytes);
}

pub(crate) proof fn enrolled_literals()
    ensures valid_literals(),
        forall|i:int| 0 <= i < 17 ==> #[trigger] b"<|im_start|>user\n"@[i] < 128,
        forall|i:int| 0 <= i < 52 ==>
            #[trigger] b"<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n"@[i] < 128,
{
    reveal_byteslit(b"<|im_start|>user\n");
    reveal_byteslit(b"<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n");
    let prefix = b"<|im_start|>user\n"@;
    let suffix = b"<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n"@;
    assert forall|i:int| 0 <= i < prefix.len() implies #[trigger] prefix[i] < 128 by {}
    assert forall|i:int| 0 <= i < suffix.len() implies #[trigger] suffix[i] < 128 by {}
    ascii_valid(prefix);
    ascii_valid(suffix);
}

proof fn user_bytes(content: Seq<u8>, user: Seq<u8>)
    requires user.len() <= 64, utf8::valid_utf8(user), content == tokenizer::format_bytes(None,user)
    ensures content.subrange(17,content.len() as int - 52) == user, utf8::valid_utf8(content)
{
    enrolled_literals();
    let prefix=b"<|im_start|>user\n"@;
    let suffix=b"<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n"@;
    assert(content =~= prefix + user + suffix);
    assert(content.subrange(17,content.len() as int - 52) =~= user);
    utf8::valid_utf8_concat(prefix,user);
    utf8::valid_utf8_concat(prefix+user,suffix);
}

// Evaluated by the proof control""")
    replace(template, "&& (valid_literals() ==> utf8::valid_utf8(value.content()))",
            "&& value.user()==user.spec_bytes() && utf8::valid_utf8(value.content())")
    replace(in_place, "(valid_literals() ==> utf8::valid_utf8(v.content()))",
            "v.user()==user && utf8::valid_utf8(v.content())")
    replace(template, "    Ok(Formatted{buffer,used})", """    proof {
        utf8::encode_utf8_valid_utf8(user@);
        user_bytes(buffer@.take(used as int), user.spec_bytes());
    }
    Ok(Formatted{buffer,used})""")
    replace(in_place, "    Ok(Formatted{buffer,used:n})", """    proof {
        super::user_bytes(buffer@.take(n as int), user);
    }
    Ok(Formatted{buffer,used:n})""")
