use vstd::prelude::*;
use vstd::utf8 as u;
use crate::production::{width, continuation};

verus! {

/// Four denotes a complete scalar, zero truncation, and one through three
/// the Rust error_len after the first unacceptable prefix.
pub open spec fn decision(width: nat, remaining: nat, second: bool, third: bool, fourth: bool) -> nat {
    if width == 0 { 1 }
    else if width == 1 { 4 }
    else if remaining < 2 { 0 }
    else if !second { 1 }
    else if width == 2 { 4 }
    else if remaining < 3 { 0 }
    else if !third { 2 }
    else if width == 3 { 4 }
    else if remaining < 4 { 0 }
    else if !fourth { 3 }
    else { 4 }
}

pub open spec fn head(bytes: Seq<u8>) -> nat
    recommends bytes.len() > 0,
{
    let a=bytes[0];
    decision(width(a),bytes.len(),bytes.len()>=2 && continuation(a,1,bytes[1]),
        bytes.len()>=3 && continuation(a,2,bytes[2]),bytes.len()>=4 && continuation(a,3,bytes[3]))
}

pub proof fn scalar(bytes:Seq<u8>)
    requires bytes.len()>0,
    ensures (head(bytes)==4) == u::valid_first_scalar(bytes),
        head(bytes)==4 ==> u::length_of_first_scalar(bytes)==width(bytes[0]),
        head(bytes)!=4 ==> u::valid_utf8(bytes)==false,
{
    let a=bytes[0];
    let b=bytes[1]; let c=bytes[2]; let d=bytes[3];
    if 0xc0<=a<=0xdf {
        assert((0xc2u8<=a <==> 0x80u32 <= (((a & 31u8) as u32)<<6 | (b & 63u8) as u32))
            && (((a & 31u8) as u32)<<6 | (b & 63u8) as u32)<0xd800u32) by(bit_vector)
            requires 0xc0u8<=a<=0xdfu8;
    } else if 0xe0<=a<=0xef && 0x80<=b<=0xbf {
        assert((a!=0xe0u8 || b>=0xa0u8) && (a!=0xedu8 || b<=0x9fu8) <==>
            (0x800u32<=(((a & 15u8) as u32)<<12 | ((b & 63u8) as u32)<<6 | (c & 63u8) as u32)
            && !(0xd800u32<=(((a & 15u8) as u32)<<12 | ((b & 63u8) as u32)<<6 | (c & 63u8) as u32)<=0xdfffu32))) by(bit_vector)
            requires 0xe0u8<=a<=0xefu8, 0x80u8<=b<=0xbfu8;
    } else if 0xf0<=a<=0xf7 && 0x80<=b<=0xbf {
        assert((a<=0xf4u8 && (a!=0xf0u8 || b>=0x90u8) && (a!=0xf4u8 || b<=0x8fu8)) <==>
            0x10000u32<=(((a & 7u8) as u32)<<18 | ((b & 63u8) as u32)<<12 | ((c & 63u8) as u32)<<6 | (d & 63u8) as u32)<=0x10ffffu32) by(bit_vector)
            requires 0xf0u8<=a<=0xf7u8, 0x80u8<=b<=0xbfu8;
    }
    if a<128 { assert(u::decode_first_codepoint(bytes)<0xd800u32) by {
        assert(((a & 0x7fu8) as u32) < 0xd800u32) by(bit_vector);
    }}
}

pub proof fn consume_scalar(bytes:Seq<u8>,index:int)
    requires 0<=index<bytes.len(),u::partial_valid_utf8(bytes,index),
        head(bytes[index..])==4,
    ensures u::partial_valid_utf8(bytes,index+width(bytes[index])),
{
    scalar(bytes[index..]);
    u::partial_valid_utf8_extend(bytes,index);
}

pub proof fn consume_ascii(bytes:Seq<u8>,index:int,count:int)
    requires 0<=index<=bytes.len(),0<=count,index+count<=bytes.len(),
        u::partial_valid_utf8(bytes,index),
        forall|i:int| index<=i<index+count ==> #[trigger] bytes[i]<128,
    ensures u::partial_valid_utf8(bytes,index+count),
{
    u::partial_valid_utf8_extend_ascii_block(bytes,index,index+count);
}

pub proof fn error_detail(bytes: Seq<u8>)
    requires bytes.len()>0,
    ensures
        (head(bytes)==0) == (width(bytes[0]) > bytes.len()
            && (bytes.len()<2 || continuation(bytes[0],1,bytes[1]))
            && (bytes.len()<3 || continuation(bytes[0],2,bytes[2]))),
        (head(bytes)==1) == (width(bytes[0])==0 ||
            (width(bytes[0])>=2 && bytes.len()>=2 && !continuation(bytes[0],1,bytes[1]))),
        (head(bytes)==2) == (width(bytes[0])>=3 && bytes.len()>=3
            && continuation(bytes[0],1,bytes[1]) && !continuation(bytes[0],2,bytes[2])),
        (head(bytes)==3) == (width(bytes[0])==4 && bytes.len()>=4
            && continuation(bytes[0],1,bytes[1]) && continuation(bytes[0],2,bytes[2])
            && !continuation(bytes[0],3,bytes[3])),
{}

pub proof fn longest_prefix(bytes:Seq<u8>,index:int,end:int)
    requires 0<=index<end<=bytes.len(),u::partial_valid_utf8(bytes,index),head(bytes[index..])!=4,
    ensures !u::valid_utf8(bytes[..end]),
{
    let all=bytes[index..];
    let small=bytes[index..end];
    if head(small)==4 {
        assert(small[0]==all[0]);
        if small.len()>=2 { assert(small[1]==all[1]); }
        if small.len()>=3 { assert(small[2]==all[2]); }
        if small.len()>=4 { assert(small[3]==all[3]); }
        assert(head(all)==4);
    }
    scalar(small);
    assert(bytes[..end][index..] =~= small);
    assert(bytes[..end][..index] =~= bytes[..index]);
    u::partial_valid_partial_invalid_utf8(bytes[..end],index);
}

pub proof fn reject(bytes:Seq<u8>,index:int)
    requires 0<=index<bytes.len(),u::partial_valid_utf8(bytes,index),head(bytes[index..])!=4,
    ensures !u::valid_utf8(bytes),u::valid_utf8(bytes[..index]),
{
    scalar(bytes[index..]);
    u::partial_valid_partial_invalid_utf8(bytes,index);
}

pub proof fn finish(bytes:Seq<u8>)
    requires u::partial_valid_utf8(bytes,bytes.len() as int),
    ensures u::valid_utf8(bytes),
{ assert(bytes[..bytes.len() as int] =~= bytes); }
}
