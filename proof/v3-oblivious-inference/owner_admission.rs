//! Decide admission on one private fixed-width record, using the same UTF-8 scan as request preparation.
#[path="fixed_utf8.rs"] mod fixed_utf8;
use vstd::prelude::*;

verus! {
#[inline(never)]
pub fn admitted(record:&[u8;65])->(yes:bool)
    ensures yes==(record[0]<=64 &&
        vstd::utf8::valid_utf8(record@.subrange(1,1+record[0] as int))),
{
    let mut buffer=[0u8;136];
    let mut i=0usize;
    while i<64
        invariant i<=64, forall|k:int| 0<=k<i ==> #[trigger] buffer@[17+k]==record@[1+k],
        decreases 64-i,
    {
        buffer[17+i]=record[1+i];
        i+=1;
    }
    let n=record[0] as usize;
    let in_range=n<=64;
    let length=if in_range {n} else {64usize};
    assert forall|j:int| 0<=j<length implies #[trigger] buffer@.subrange(17,17+length as int)[j]
        ==record@.subrange(1,1+length as int)[j] by { assert(buffer@[17+j]==record@[1+j]); }
    assert(buffer@.subrange(17,17+length as int) =~= record@.subrange(1,1+length as int));
    let valid=fixed_utf8::valid(&buffer,length);
    in_range & valid
}
}
