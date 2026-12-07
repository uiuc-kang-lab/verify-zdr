//! Reverse UTF-8 recognition over the 64 public user positions.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8;

verus! {
spec fn state(buffer:Seq<u8>,len:int,i:int)->bool {
    i<=len && utf8::valid_utf8(buffer.subrange(17+i,17+len))
}

#[inline(always)]
fn continuation(b:u8)->(v:bool)
    ensures v==utf8::is_continuation_byte(b),
{ (128<=b) & (b<192) }

pub(super) fn valid(buffer:&[u8;136],len:usize)->(ok:bool)
    requires len<=64,
    ensures ok==utf8::valid_utf8(buffer@.subrange(17,17+len as int)),
{
    let mut i=64usize;
    let mut s1=len==64;
    let mut s2=false;
    let mut s3=false;
    let mut s4=false;
    while i>0
        invariant i<=64,len<=64,
            s1==state(buffer@,len as int,i as int),
            s2==state(buffer@,len as int,i+1),
            s3==state(buffer@,len as int,i+2),
            s4==state(buffer@,len as int,i+3),
        decreases i,
    {
        i-=1;
        let a=buffer[17+i];
        let b=buffer[18+i];
        let c=buffer[19+i];
        let d=buffer[20+i];
        let one=a<128;
        let two=(194<=a) & (a<=223) & continuation(b);
        let three=(224<=a) & (a<=239) & continuation(b) & continuation(c)
            & ((a!=224) | (b>=160)) & ((a!=237) | (b<160));
        let four=(240<=a) & (a<=244) & continuation(b) & continuation(c) & continuation(d)
            & ((a!=240) | (b>=144)) & ((a!=244) | (b<144));
        let next=(i==len) | (one & s1) | (two & s2) | (three & s3) | (four & s4);
        proof {
            let text=buffer@.subrange(17+i,17+len as int);
            if i<len {
                let w=utf8::length_of_first_codepoint(text);
                assert(forall|k:int| 0<=k<text.len() ==> #[trigger] text[k]==buffer@[17+i+k]);
                assert(utf8::valid_first_scalar(text) ==
                    ((one && i+1<=len) || (two && i+2<=len) ||
                     (three && i+3<=len) || (four && i+4<=len))) by {
                    scalar_limits(a,b,c,d);
                }
                if utf8::valid_first_scalar(text) {
                    assert(utf8::pop_first_scalar(text) =~= buffer@.subrange(17+i+w,17+len as int));
                }
            }
            assert(next==state(buffer@,len as int,i as int));
        }
        s4=s3;
        s3=s2;
        s2=s1;
        s1=next;
    }
    s1
}

#[verifier::bit_vector]
proof fn scalar_limits(a:u8,b:u8,c:u8,d:u8)
    ensures ({
        let cp2=(((a&31) as u32)<<6)|((b&63) as u32);
        let cp3=(((a&15) as u32)<<12)|(((b&63) as u32)<<6)|((c&63) as u32);
        let cp4=(((a&7) as u32)<<18)|(((b&63) as u32)<<12)|(((c&63) as u32)<<6)|((d&63) as u32);
        &&& a<128 ==> (a&127)==a
        &&& 192<=a<224 ==> (cp2>=128)==(a>=194) && cp2<0xd800
        &&& 224<=a<240 && 128<=b<192 ==> (cp3>=2048 && !(0xd800<=cp3<=0xdfff))
             == ((a!=224 || b>=160) && (a!=237 || b<160))
        &&& 240<=a<248 && 128<=b<192 ==> (65536<=cp4<=0x10ffff)
             == (a<=244 && (a!=240 || b>=144) && (a!=244 || b<144))
    }),
{}
}
