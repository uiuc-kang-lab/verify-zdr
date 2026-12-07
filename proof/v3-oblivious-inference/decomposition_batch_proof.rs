//! Semantic composition of the fixed batch with normalization's bounded scratch.
#[path="byte_slots.rs"]
mod byte_slots;
#[path="guarded_template.rs"]
mod guarded_template;
#[path="formatted_template.rs"]
mod formatted_template;
#[path="fixed_suffix.rs"]
mod fixed_suffix;
use confined_inference::tokenizer::{self, TokenizerError, verified_normalization as norm};
use vstd::prelude::*;

verus! {
// All 133 kernel outputs exist before the caller folds the active prefix.
// Contents of inactive slots are deliberately unconstrained.
pub open spec fn apply(rows:Seq<Seq<u32>>, active:nat, xs:Seq<u32>, cap:nat)
    ->Result<Seq<u32>,TokenizerError>
    recommends active<=rows.len()
    decreases active,
{
    if active==0 {Ok(xs)}
    else if xs.len()+rows[0].len()>cap {Err(TokenizerError::ScratchTooSmall)}
    else {
        apply(rows.drop_first(),(active-1) as nat,
              norm::insert_many(xs,rows[0],rows[0].len()),cap)
    }
}

pub proof fn active_rows(text:Seq<char>,rows:Seq<Seq<u32>>,xs:Seq<u32>,cap:nat)
    requires text.len()<=rows.len(),
        forall|i:int| 0<=i<text.len() ==>
            norm::decomposition_value(text[i] as u32)==Ok(#[trigger] rows[i]),
    ensures apply(rows,text.len(),xs,cap)==norm::decompose_from(text,xs,cap),
    decreases text.len(),
{
    reveal(norm::decompose_from);
    if text.len()>0 {
        assert(norm::decomposition_value(text[0] as u32)==Ok(rows[0]));
        if xs.len()+rows[0].len()<=cap {
            let rest=text.drop_first();
            let tail=rows.drop_first();
            assert forall|i:int| 0<=i<rest.len() implies
                norm::decomposition_value(rest[i] as u32)==Ok(#[trigger] tail[i]) by {
                assert(rest[i]==text[i+1] && tail[i]==rows[i+1]);
            }
            active_rows(rest,tail,norm::insert_many(xs,rows[0],rows[0].len()),cap);
        }
    }
}
}

use vstd::utf8;
verus! {
// Read one four-byte window per position; omit inactive slots on consumption.
pub open spec fn active_windows(bytes:Seq<u8>, used:nat)->Seq<char>
    recommends used+3<=bytes.len()
    decreases used,
{
    if used==0 { Seq::empty() } else {
        let tail=active_windows(bytes.drop_first(),(used-1) as nat);
        if utf8::is_continuation_byte(bytes[0]) {tail}
        else {seq![utf8::decode_first_scalar(bytes.take(4)) as char]+tail}
    }
}

proof fn skip_continuations(bytes:Seq<u8>,used:nat,k:nat)
    requires used+3<=bytes.len(), k<=used,
        forall|i:int| 0<=i<k ==> utf8::is_continuation_byte(#[trigger] bytes[i]),
    ensures active_windows(bytes,used)==active_windows(bytes.skip(k as int),(used-k) as nat),
    decreases k,
{
    if k==0 {assert(bytes.skip(0) =~= bytes);}
    else {
        let tail=bytes.drop_first();
        assert forall|i:int| 0<=i<k-1 implies utf8::is_continuation_byte(#[trigger] tail[i]) by {
            assert(tail[i]==bytes[i+1]);
        }
        skip_continuations(tail,(used-1) as nat,(k-1) as nat);
        assert(tail.skip(k as int-1) =~= bytes.skip(k as int));
    }
}

pub proof fn packed_text(bytes:Seq<u8>,used:nat)
    requires used+3<=bytes.len(),utf8::valid_utf8(bytes.take(used as int)),
    ensures active_windows(bytes,used)==utf8::decode_utf8(bytes.take(used as int)),
    decreases used,
{
    let input=bytes.take(used as int);
    if used>0 {
        let width=utf8::length_of_first_scalar(input);
        let window=bytes.take(4);
        assert(1<=width<=4 && width<=used);
        assert forall|i:int| 0<=i<width implies window[i]==input[i] by {};
        assert(utf8::valid_first_scalar(window));
        assert(utf8::decode_first_scalar(window)==utf8::decode_first_scalar(input));
        let tail=bytes.drop_first();
        assert forall|i:int| 0<=i<width-1 implies utf8::is_continuation_byte(#[trigger] tail[i]) by {
            assert(tail[i]==input[i+1]);
        }
        skip_continuations(tail,(used-1) as nat,(width-1) as nat);
        let rest=bytes.skip(width);
        assert(rest =~= tail.skip(width-1));
        assert(rest.take(used as int-width) =~= utf8::pop_first_scalar(input));
        packed_text(rest,(used-width) as nat);
    }
}
}

use vstd::string::StringSliceAdditionalSpecFns;
verus! {
// Compose the trusted formatter, prefix validation, and byte-window theorem.
// The formatter has access to the first 133 bytes. The guard may contain
// arbitrary bytes because the decoder never treats it as active input.
pub fn check_formatted_windows(user:&str,buffer:&mut [u8;136])->(result:Result<usize,TokenizerError>)
    ensures user.spec_bytes().len()<=64 && utf8::valid_utf8(tokenizer::format_bytes(None,user.spec_bytes())) ==> result.is_ok(),
        result matches Ok(n) ==> n<=133 &&
        final(buffer)@.take(n as int)==tokenizer::format_bytes(None,user.spec_bytes()) &&
        active_windows(final(buffer)@,n as nat)==utf8::decode_utf8(tokenizer::format_bytes(None,user.spec_bytes())),
{
    let prefix=&mut buffer[..133];
    let n=tokenizer::format_chat(None,user,prefix)?;
    assert(prefix@.take(n as int)==tokenizer::format_bytes(None,user.spec_bytes()));
    assert(buffer@.take(n as int) =~= tokenizer::format_bytes(None,user.spec_bytes()));
    let text=guarded_template::text(buffer,n)?;
    proof { packed_text(buffer@,n as nat); }
    Ok(n)
}
}

// Run once in the verification job, outside request handling.
fn main() {
    assert!(formatted_template::check_literals());
    for size in 0..=64 {
        let prompt = "x".repeat(size);
        let mut reference = [0u8;133];
        let n = tokenizer::format_chat(None,&prompt,&mut reference).unwrap();
        let mut buffer = [0xa5;136];
        assert_eq!(fixed_suffix::format_into(&prompt,&mut buffer).unwrap(),n);
        assert_eq!(buffer[..n],reference[..n]);
        assert!(buffer[n..].iter().all(|&b| b==0xa5));
    }
}

verus! {
pub(crate) fn constructed_windows<'v>(view:&'v formatted_template::Formatted)->(out:(&'v [u8;136],usize))
    requires view.size()<=133, utf8::valid_utf8(view.content()),
    ensures out.1==view.size(),
        active_windows(out.0@,out.1 as nat)==utf8::decode_utf8(view.content()),
{
    let (backing,n)=view.parts();
    proof { packed_text(backing@,n as nat); }
    (backing,n)
}
}
