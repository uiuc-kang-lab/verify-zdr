//! Read at most 64 admitted bytes plus the overlength probe into the user field.
use super::{read_to_limit,Source};
use vstd::prelude::*;

verus! {
pub fn read_into<S:Source>(source:&mut S,buffer:&mut [u8;136])->(out:Result<Option<usize>,S::Error>)
    ensures match out {
        Ok(Some(n)) => n<=64 && final(source).received()==old(source).received()
            +final(buffer)@.subrange(17,17+n as int) &&
            final(source).eof_count()==old(source).eof_count()+1,
        Ok(None) => final(source).received()==old(source).received()+final(buffer)@.subrange(17,82)
            && final(source).eof_count()==old(source).eof_count(),
        Err(_) => final(source).received().len()<=old(source).received().len()+65,
    },
{
    let window=&mut buffer[17..82];
    let result=read_to_limit(source,window);
    proof {
        if let Ok(Some(n))=result {
            assert(window@.take(n as int) =~= buffer@.subrange(17,17+n as int));
        }
    }
    result
}
}
