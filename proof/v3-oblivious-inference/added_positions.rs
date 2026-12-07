//! Evaluate added-token recognition once per public byte position.
use super::fixed_added;
use super::super::category_cache::fixed_piece::pick;
#[cfg(verus_keep_ghost)]
use crate::tokenizer::verified_encode::{added_model,next_added};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::*;

verus! {
pub(crate) type Rows = [(u32,usize);261];

pub(crate) open spec fn agrees(row:(u32,usize),suffix:Seq<u8>)->bool {
    if row.1==0 {row.0==0 && added_model(suffix) is None}
    else {added_model(suffix)==Some((row.0,row.1 as nat)) &&
        row.1<=suffix.len() && is_char_boundary(suffix,row.1 as int)}
}

#[verifier::opaque]
pub(crate) open spec fn describes(rows:&Rows,text:Seq<u8>)->bool {
    forall|i:int| 0<=i<261 ==> agrees(#[trigger] rows@[i],
        if i<text.len() {text.skip(i)} else {Seq::empty()})
}

#[inline(never)]
pub(crate) fn fill(raw:&[u8],len:usize,rows:&mut Rows)
    requires raw.len()==261,len<=261,valid_utf8(raw@.take(len as int)),
    ensures describes(final(rows),raw@.take(len as int)),
{
    proof {reveal(describes);}
    let ghost text=raw@.take(len as int);
    let mut i=0usize;
    while i<261
        invariant raw.len()==261,len<=261,i<=261,text==raw@.take(len as int),valid_utf8(text),
            forall|k:int| 0<=k<i ==> agrees(#[trigger] rows@[k],
                if k<len {text.skip(k)} else {Seq::empty()}),
        decreases 261-i,
    {
        let candidate=(i<len) & (raw[i]==60);
        let n=pick(candidate,len.wrapping_sub(i),0);
        proof {
            if candidate {
                is_char_boundary_start_end_of_seq(text);
                if i>0 {is_char_boundary_iff_not_is_continuation_byte(text,i as int);}
                valid_utf8_split(text,i as int);
                assert(text.skip(i as int) =~= raw@.subrange(i as int,i+n));
            } else {
                assert(raw@.subrange(i as int,i+n) =~= Seq::<u8>::empty());
                if i<len {assert(text.skip(i as int)[0]!=60);}
            }
        }
        let row=fixed_added::added_at(raw,i,n);
        assert(agrees(row,if i<len {text.skip(i as int)} else {Seq::empty()}));
        rows[i]=row;
        i+=1;
    }
}

#[inline(never)]
pub(crate) fn lookup(rows:&Rows,position:usize,len:usize,Ghost(text):Ghost<Seq<u8>>)
    ->(out:(u32,usize,usize))
    requires position<len<=261,text.len()==len,valid_utf8(text),is_char_boundary(text,position as int),
        describes(rows,text),
    ensures agrees((out.0,out.1),text.skip(position as int)),
        out.2==next_added(text.skip(position as int),1),0<out.2<=len-position,
        is_char_boundary(text.skip(position as int),out.2 as int),
{
    let ghost suffix=text.skip(position as int);
    proof {valid_utf8_split(text,position as int);is_char_boundary_start_end_of_seq(suffix);reveal(next_added);}
    let mut end=len;
    let mut id=0u32;
    let mut size=0usize;
    let mut i=261usize;
    while i>0
        invariant i<=261,position<len<=261,len==text.len(),suffix==text.skip(position as int),
            valid_utf8(suffix),describes(rows,text), position<end<=len,
            i<=position ==> agrees((id,size),suffix),
            is_char_boundary(suffix,end-position),
            end-position==next_added(suffix,if i>position {i-position} else {1int}),
        decreases i,
    {
        i-=1;
        let row=rows[i];
        proof {
            reveal(describes);
            if i==position {assert(agrees(row,suffix));}
            if position<i {
                reveal(next_added);
                if i<len {
                    let k=i-position;
                    assert(text.skip(i as int) =~= suffix.skip(k));
                    assert(agrees(row,text.skip(i as int)));
                    if row.1!=0 {
                        assert(suffix[k]==60);
                        is_char_boundary_iff_not_is_continuation_byte(suffix,k);
                    }
                } else {assert(agrees(row,Seq::empty()));}
            }
        }
        end=pick((i>position) & (row.1!=0),i,end);
        id=pick(i==position,row.0 as usize,id as usize) as u32;
        size=pick(i==position,row.1,size);
    }
    (id,size,end-position)
}

pub(crate) fn clear(rows:&mut Rows)
    ensures forall|i:int| 0<=i<261 ==> #[trigger] final(rows)@[i]==(0u32,0usize),
{
    let mut i=0;
    while i<261
        invariant i<=261,forall|k:int| 0<=k<i ==> #[trigger] rows@[k]==(0u32,0usize),
        decreases 261-i,
    {rows[i]=(0,0);i+=1;}
    core::hint::black_box(&*rows);
}
}
