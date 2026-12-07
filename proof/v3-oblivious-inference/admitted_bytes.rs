// Encode a canonical composed record whose complete UTF-8 encoding fits.
verus! {
#[inline(never)]
pub(super) fn admitted(chars:&[u32], count:usize, bytes:&mut [u8]) -> (used:usize)
    requires count<=165<=chars.len(), old(bytes).len()==261,
        encode_from(chars@.take(count as int),0,Seq::empty(),261).is_ok(),
    ensures used<=261, final(bytes).len()==261, utf8::valid_utf8(final(bytes)@.take(used as int)),
        encode_from(chars@.take(count as int),0,Seq::empty(),261)==Ok(final(bytes)@.take(used as int)),
{
    let ghost input=chars@.take(count as int);
    let mut i=0usize;
    let mut used=0usize;
    assert(bytes@.take(0) =~= Seq::<u8>::empty());
    while i<165
        invariant i<=165, used<=261, bytes.len()==261, input==chars@.take(count as int),
            input.len()==count, count<=165<=chars.len(), utf8::valid_utf8(bytes@.take(used as int)),
            encode_from(input,0,Seq::empty(),261).is_ok(),
            encode_from(input,0,Seq::empty(),261)==encode_from(input,
                if i<count {i as int} else {count as int},bytes@.take(used as int),261),
        decreases 165-i,
    {
        let cp=chars[i];
        let (encoded,n,_)=scalar(cp);
        let live=i<count;
        let ghost before=bytes@.take(used as int);
        proof {
            if live {
                assert(cp==input[i as int]);
                reveal(encode_from);
                assert(utf8::is_scalar(cp) && used+n<=261);
            }
        }
        place(bytes,used,n,encoded,live);
        proof {
            if live {
                let c=cp as char;
                assert(c as u32==cp);
                utf8::encode_utf8_valid_utf8(seq![c]);
                utf8::encode_utf8_push(Seq::empty(),c);
                assert(Seq::empty().push(c) =~= seq![c]);
                assert(utf8::encode_utf8(seq![c]) =~= encoded@.take(n as int));
                utf8::valid_utf8_concat(before,encoded@.take(n as int));
                assert(bytes@.take(used as int+n as int) =~= before+encoded@.take(n as int));
            } else { assert(bytes@.take(used as int) =~= before); }
        }
        used+=masked(live,n as u64,0) as usize;
        i+=1;
    }
    proof {reveal(encode_from);}
    used
}
}
