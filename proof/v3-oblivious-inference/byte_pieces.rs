//! The pinned pretokenizer's category and boundary rules on normalized bytes.
use super::normalized_view::Text;
use crate::tokenizer::{verified_core::word, verified_tables::{LETTERS,NUMBERS,SPACES}};
#[cfg(verus_keep_ghost)]
use crate::tokenizer::{verified_core::range_search, verified_pieces::*};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::*;

verus! {
fn category(table:&[u8], cp:u32)->(ok:bool)
    ensures ok==range_search(table@,cp,0,table@.len() as int/8),
{
    let mut lo=0usize;
    let mut hi=table.len()/8;
    while lo<hi
        invariant lo<=hi<=table.len()/8,
            range_search(table@,cp,0,table@.len() as int/8)==range_search(table@,cp,lo as int,hi as int),
        decreases hi-lo,
    {
        let mid=lo+(hi-lo)/2;
        proof {reveal(range_search);}
        if cp<word(table,2*mid) {hi=mid;}
        else if cp>word(table,2*mid+1) {lo=mid+1;}
        else {return true;}
    }
    proof {reveal(range_search);}
    false
}

fn accepts(cp:u32,kind:u8)->(ok:bool)
    requires is_scalar(cp),
    ensures ok==accepted(cp as char,kind),
{
    if kind==0 {category(LETTERS,cp)}
    else if kind==1 {!category(SPACES,cp) && !category(LETTERS,cp) && !category(NUMBERS,cp)}
    else if kind==2 {cp==13 || cp==10}
    else {category(SPACES,cp)}
}

fn scan(text:Text,start:usize,kind:u8)->(out:(usize,usize,usize,usize))
    requires start<=text@.len(),
    ensures start<=out.0<=text@.len(),out.0==scan_end(text@,start as int,kind),
        out.1==prefix_bytes(text@,out.0 as int),out.1<=text.spec_bytes().len(),
        out.2==if out.0>start {prefix_bytes(text@,out.0 as int-1)} else {0},
        out.3==last_newline(text@,start as int,out.0 as int),
{
    let _=text.as_bytes();
    let limit=text.len();
    let mut rest=text;
    let mut count=0usize;
    let mut bytes=0usize;
    let mut previous=0usize;
    let mut last=0usize;
    proof {reveal(last_newline);}
    while rest.len()>0
        invariant limit==text.spec_bytes().len(),count<=bytes,start<=text@.len(), count<=text@.len(),rest@==text@.skip(count as int),
            rest.spec_bytes().len()+bytes==text.spec_bytes().len(), encode_utf8(text@)==text.spec_bytes(),
            bytes==prefix_bytes(text@,count as int),
            count>=start ==> scan_end(text@,start as int,kind)==scan_end(text@,count as int,kind),
            previous==if count>start {prefix_bytes(text@,count as int-1)} else {0},
            last==last_newline(text@,start as int,count as int),
        decreases rest.spec_bytes().len(),
    {
        let (cp,width)=rest.first();
        assert(cp==text@[count as int] as u32);
        if count>=start && !accepts(cp,kind) {proof {reveal(scan_end);} return (count,bytes,previous,last);}
        if count>=start {previous=bytes;}
        bytes+=width;
        if count>=start && (cp==13 || cp==10) {last=bytes;}
        let next=rest.split_at(width).1;
        assert(next@ =~= text@.skip(count as int+1));
        rest=next;
        proof {prefix_next(text@,count as int);reveal(last_newline);reveal(scan_end);}
        count+=1;
    }
    assert(rest.spec_bytes() =~= Seq::<u8>::empty());
    proof {reveal(scan_end);}
    (count,bytes,previous,last)
}

fn at(text:Text,index:usize)->(out:(u32,usize))
    ensures index<text@.len() ==> out.0==text@[index as int] as u32 &&
        out.1==encode_scalar(out.0).len(), index>=text@.len() ==> out==(0u32,0usize),
{
    let mut rest=text;
    let mut i=0usize;
    while rest.len()>0
        invariant i<=index,i<=text@.len(),rest@==text@.skip(i as int),
        decreases rest.spec_bytes().len(),
    {
        let r=rest.first();
        if i==index {return r;}
        let next=rest.split_at(r.1).1;
        assert(next@ =~= text@.skip(i as int+1));
        rest=next;
        i+=1;
    }
    assert(rest.spec_bytes() =~= Seq::<u8>::empty());
    (0,0)
}

fn lower_cp(cp:u32)->(out:u32)
    requires is_scalar(cp),
    ensures out==lower(cp as char) as u32,
{ if 65<=cp && cp<=90 {cp+32} else {cp} }

pub(crate) fn length(text:Text)->(out:usize)
    requires text.spec_bytes().len()>0,
    ensures 0<out<=text.spec_bytes().len(),out==piece_model(text.spec_bytes()),
        is_char_boundary(text.spec_bytes(),out as int),
{
    let b=text.as_bytes();
    let (first,width)=text.first();
    if first==39 {
        let (second,w2)=at(text,1);
        if w2!=0 {
            assert(second==text@[1] as u32);
            let s=lower_cp(second);
            if s==115 || s==116 || s==109 || s==100 || second==383 {
                proof {prefix_properties(text@,2);prefix_next(text@,0);prefix_next(text@,1);}
                return 1+w2;
            }
            let (third,w3)=at(text,2);
            if w3!=0 {
                let t=lower_cp(third);
                if ((s==114 || s==118) && t==101) || (s==108 && t==108) {
                    proof {lower_ascii_width(text@[1]);lower_ascii_width(text@[2]);
                        prefix_properties(text@,3);prefix_next(text@,0);prefix_next(text@,1);prefix_next(text@,2);}
                    return 3;
                }
            }
        }
    }
    let start=if first!=13 && first!=10 && !category(LETTERS,first) && !category(NUMBERS,first) {1} else {0};
    let letters=scan(text,start,0);
    if letters.0>start {proof {prefix_properties(text@,letters.0 as int);}return letters.1;}
    if category(NUMBERS,first) {proof {prefix_properties(text@,1);prefix_next(text@,0);}return width;}
    let pstart=if first==32 {1} else {0};
    let p=scan(text,pstart,1);
    if p.0>pstart {
        let lines=scan(text,p.0,2);
        proof {prefix_properties(text@,lines.0 as int);}
        return lines.1;
    }
    let spaces=scan(text,0,3);
    if spaces.3!=0 {proof {last_newline_properties(text@,0,spaces.0 as int);}return spaces.3;}
    proof {prefix_properties(text@,spaces.0 as int);}
    if spaces.0!=0 {
        if spaces.1<text.len() && spaces.0>1 {proof {prefix_properties(text@,spaces.0 as int-1);}return spaces.2;}
        return spaces.1;
    }
    proof {prefix_properties(text@,1);prefix_next(text@,0);}
    width
}
}
