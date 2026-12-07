//! Compose the bounded EOF reader with the deployed in-place template constructor.
use vstd::prelude::*;
use confined_inference::tokenizer::{self,TokenizerError};
use confined_boundary::prompt::{Source,read_to_limit};
mod formatted_template;
mod template_reader;

verus! {
pub(crate) fn read_template<'a,S:Source>(source:&mut S,buffer:&'a mut [u8;136])
    ->(out:Result<Option<Result<formatted_template::Formatted<'a>,TokenizerError>>,S::Error>)
    ensures ({
        let before=old(source).received();
        let after=final(source).received();
        let input=after.skip(before.len() as int);
        &&& out matches Ok(Some(r)) ==> before+input==after &&
            input.len()<=64 && final(source).eof_count()==old(source).eof_count()+1 &&
            r.is_ok()==vstd::utf8::valid_utf8(input) &&
            (r matches Ok(v) ==> v.content()==tokenizer::format_bytes(None,input)
                && v.size()==69+input.len())
        &&& out matches Ok(None) ==> after.len()==before.len()+65 &&
            final(source).eof_count()==old(source).eof_count()
        &&& out.is_err() ==> after.len()<=before.len()+65
    }),
{
    let ghost before=source.received();
    let filled=template_reader::read_into(source,buffer)?;
    if let Some(n)=filled {
        let ghost input=source.received().skip(before.len() as int);
        assert(buffer@.subrange(17,17+n as int) =~= input);
        Ok(Some(formatted_template::in_place_format::finish(buffer,n)))
    } else { Ok(None) }
}
}

// Check the actual constructor with the length passed by prepare_padded_read.
#[cfg(pad_rejections)]
verus! {
pub(crate) fn selected_template<'a>(buffer:&'a mut [u8;136],len:usize)
    ->(out:(bool,Result<formatted_template::Formatted<'a>,TokenizerError>))
    requires len<=64,
    ensures ({
        let user=old(buffer)@.subrange(17,17+len as int);
        let selected=if out.0 {user} else {Seq::empty()};
        &&& out.0==vstd::utf8::valid_utf8(user)
        &&& out.1 matches Ok(view) && view.content()==tokenizer::format_bytes(None,selected)
            && view.size()==69+selected.len()
    }),
{
    use formatted_template::in_place_format::{finish,rejection_padding};
    #[cfg(not(canonical_input))]
    let (selected,valid)=rejection_padding::select(buffer,len);
    #[cfg(canonical_input)]
    let (selected,valid)=formatted_template::in_place_format::canonical_input::select(buffer,len);
    let view=finish(buffer,selected);
    (valid,view)
}
}

#[cfg(canonical_input)]
verus! {
// Compare the complete arguments passed on to prepare_read. Malformed
// lengths may differ, and initial bytes outside either prompt are arbitrary.
pub(crate) fn canonical_pair(left:&mut [u8;136],ln:usize,right:&mut [u8;136],rn:usize)
    ->(result:((usize,bool),(usize,bool)))
    requires ln<=64,rn<=64,
    ensures ({
        let a=old(left)@.subrange(17,17+ln as int);
        let b=old(right)@.subrange(17,17+rn as int);
        let same=a==b || (!vstd::utf8::valid_utf8(a) && !vstd::utf8::valid_utf8(b));
        (result.0==result.1 && final(left)@==final(right)@)==same
    }),
{
    use formatted_template::in_place_format::canonical_input::select;
    let a=select(left,ln);
    let b=select(right,rn);
    let ghost x=old(left)@.subrange(17,17+ln as int);
    let ghost y=old(right)@.subrange(17,17+rn as int);
    proof { if x==y || (!vstd::utf8::valid_utf8(x) && !vstd::utf8::valid_utf8(y)) {
        assert(a==b);
        assert forall|j:int| 0<=j<136 implies #[trigger] left@[j]==#[trigger] right@[j] by {
            if 17<=j<17+a.0 {assert(x[j-17]==y[j-17]);}
        }
        assert(left@ =~= right@);
    } }
    (a,b)
}
}
