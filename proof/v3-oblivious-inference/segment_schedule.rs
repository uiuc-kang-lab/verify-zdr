//! One packed entry per physical offset, consumed in increasing address order.
use super::added_positions::{self, Rows};
use super::super::category_cache::fixed_piece::pick;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::tokenizer::verified_encode::next_added;
#[cfg(verus_keep_ghost)]
use vstd::utf8::*;

verus! {
#[derive(Copy,Clone)]
#[repr(C)]
pub(crate) struct Slot { pub id:u32, pub size:u16, pub end:u16 }
pub(crate) const EMPTY:Slot=Slot{id:0,size:0,end:0};
pub(crate) type Schedule=[Slot;261];

pub(crate) open spec fn correct(slot:Slot,text:Seq<u8>,pos:int)->bool {
    let suffix=text.skip(pos);
    added_positions::agrees((slot.id,slot.size as usize),suffix) &&
        pos<slot.end<=text.len() && slot.end-pos==next_added(suffix,1) &&
        is_char_boundary(suffix,slot.end-pos)
}

#[verifier::opaque]
pub(crate) open spec fn describes(slots:&Schedule,text:Seq<u8>)->bool {
    forall|p:int| 0<=p<text.len() && is_char_boundary(text,p) ==>
        correct(#[trigger] slots@[p],text,p)
}

spec fn nearest(text:Seq<u8>,p:int,i:usize,end:usize)->bool {
    let suffix=text.skip(p);
    end>p && next_added(suffix,i-p)==end-p && is_char_boundary(suffix,end-p)
}

#[inline(never)]
pub(crate) fn build(rows:&Rows,len:usize,slots:&mut Schedule,Ghost(text):Ghost<Seq<u8>>)
    requires len==text.len(),len<=261,valid_utf8(text),added_positions::describes(rows,text),
    ensures describes(final(slots),text),
{
    proof {reveal(describes);}
    let mut i=261usize;
    let mut end=len;
    proof {
        assert forall|p:int| 0<=p<i && p<len && is_char_boundary(text,p)
            implies #[trigger] nearest(text,p,i,end) by {
            valid_utf8_split(text,p);
            is_char_boundary_start_end_of_seq(text.skip(p));
            reveal(next_added);
        }
    }
    while i>0
        invariant i<=261,len<=261,end<=len,len==text.len(),valid_utf8(text),
            added_positions::describes(rows,text),
            forall|p:int| i<=p<len && is_char_boundary(text,p) ==> correct(#[trigger] slots@[p],text,p),
            forall|p:int| 0<=p<i && p<len && is_char_boundary(text,p) ==> #[trigger] nearest(text,p,i,end),
        decreases i,
    {
        let j=i-1;
        let row=rows[j];
        proof {
            reveal(added_positions::describes);
            if j<len && is_char_boundary(text,j as int) {
                assert(nearest(text,j as int,i,end));
                assert(added_positions::agrees(row,text.skip(j as int)));
            }
        }
        slots[j]=Slot{id:row.0,size:row.1 as u16,end:end as u16};
        let next=pick(row.1!=0,j,end);
        proof {
            assert forall|p:int| 0<=p<j && p<len && is_char_boundary(text,p) implies #[trigger] nearest(text,p,j,next) by {
                let b=text.skip(p);
                valid_utf8_split(text,p);
                assert(nearest(text,p,i,end));
                reveal(next_added);
                if j<len {
                    assert(b.skip(j-p) =~= text.skip(j as int));
                    assert(added_positions::agrees(row,text.skip(j as int)));
                    if row.1!=0 {
                        assert(b[j-p]==60);
                        is_char_boundary_iff_not_is_continuation_byte(b,j-p);
                    }
                } else {
                    reveal(added_positions::describes);
                    assert(added_positions::agrees(row,Seq::empty()));
                }
            }
        }
        i=j;
        end=next;
    }
}

#[inline(never)]
pub(crate) fn read(slots:&Schedule,i:usize)->(v:Slot)
    requires i<261,
    ensures v==slots@[i as int],
{ core::hint::black_box(slots[i]) }

pub(crate) proof fn entry(slots:&Schedule,text:Seq<u8>,p:int)
    requires describes(slots,text),0<=p<text.len(),is_char_boundary(text,p),
    ensures correct(slots@[p],text,p),
{reveal(describes);}

#[inline(never)]
pub(crate) fn drain(slots:&Schedule,start:usize)
    requires start<=261,
{
    let mut i=start;
    while i<261 invariant i<=261, decreases 261-i,
    {let _=read(slots,i);i+=1;}
}

pub(crate) fn clear(slots:&mut Schedule)
    ensures forall|k:int| 0<=k<261 ==> #[trigger] final(slots)@[k]==EMPTY,
{
    let mut i=0usize;
    while i<261 invariant i<=261,forall|k:int| 0<=k<i ==> #[trigger] slots@[k]==EMPTY, decreases 261-i,
    {slots[i]=EMPTY;i+=1;}
    core::hint::black_box(&*slots);
}
}
