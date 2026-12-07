// The register loop counts scalars and advances by the scalar's UTF-8 width.
// Only the whitespace path needs the previous and last-newline byte offsets.
use vstd::prelude::*;
use vstd::utf8::*;
use crate::tokenizer::verified_pieces as p;

verus! {
pub type Scan = (int,nat,nat,nat);
pub open spec fn scan(s:Seq<char>, start:int, kind:u8, i:int, offset:nat, prev:nat, last:nat) -> Scan
    decreases s.len()-i,
{
    if i<0 || i>=s.len() || (i>=start && !p::accepted(s[i],kind)) {
        (i,offset,prev,last)
    } else {
        let next=offset+encode_scalar(s[i] as u32).len();
        scan(s,start,kind,i+1,next,if i>=start {offset} else {prev},
            if i>=start && p::newline(s[i]) {next} else {last})
    }
}

pub proof fn scan_law(s:Seq<char>, start:int, kind:u8,i:int)
    requires 0<=start<=s.len(), 0<=i<=s.len(),
    ensures ({
        let pos=if i<start {start} else {i};
        let stop=p::scan_end(s,pos,kind);
        let res=scan(s,start,kind,i,p::prefix_bytes(s,i),
            if i>start {p::prefix_bytes(s,i-1)} else {0}, p::last_newline(s,start,i));
        start<=stop<=s.len() && res==(stop,p::prefix_bytes(s,stop),
            if stop>start {p::prefix_bytes(s,stop-1)} else {0},p::last_newline(s,start,stop))
    }),
    decreases s.len()-i,
{
    reveal(p::scan_end); reveal(p::last_newline);
    if i<s.len() && (i<start || p::accepted(s[i],kind)) {
        p::prefix_next(s,i);
        scan_law(s,start,kind,i+1);
    }
}
pub open spec fn run(s:Seq<char>,start:int,kind:u8) -> Scan { scan(s,start,kind,0,0,0,0) }
pub proof fn run_law(s:Seq<char>,start:int,kind:u8)
    requires 0<=start<=s.len(),
    ensures ({
        let j=p::scan_end(s,start,kind); let r=run(s,start,kind);
        start<=j<=s.len() && r==(j,p::prefix_bytes(s,j),
            if j>start {p::prefix_bytes(s,j-1)} else {0}, p::last_newline(s,start,j))
    }),
{
    scan_law(s,start,kind,0);
    reveal(p::last_newline);
    assert(s.take(0) =~= Seq::<char>::empty());
}
pub open spec fn lower_word(c:char) -> int {
    if 65<=c as int<=90 { c as int+32 } else { c as int }
}
pub proof fn lower_law(c:char)
    ensures lower_word(c)==p::lower(c) as int,
{}
pub open spec fn contraction(s:Seq<char>) -> nat {
    if s.len()<2 || s[0] as int!=39 {0}
    else {
        let z=lower_word(s[1]);
        if z==115 || z==116 || z==109 || z==100 || s[1] as int==383 {1+encode_scalar(s[1] as u32).len()}
        else if s.len()>=3 && (((z==114 || z==118) && lower_word(s[2])==101)
            || (z==108 && lower_word(s[2])==108)) {3}
        else {0}
    }
}
pub proof fn contraction_law(s:Seq<char>)
    ensures (p::contraction(s)==0 ==> contraction(s)==0),
        (p::contraction(s)!=0 ==> 0<contraction(s)==p::prefix_bytes(s,p::contraction(s))),
{
    if s.len()>=2 && s[0]=='\'' {
        lower_law(s[1]); p::prefix_next(s,0); p::prefix_next(s,1);p::scalar_width(s[1]);
        assert(s.take(0) =~= Seq::<char>::empty());
        if s.len()>=3 {
            lower_law(s[2]);p::prefix_next(s,2);
            if p::lower(s[1])<='\u{7f}' {p::lower_ascii_width(s[1]);}
            if p::lower(s[2])<='\u{7f}' {p::lower_ascii_width(s[2]);}
        }
    }
}

pub open spec fn word_width(cp:u32) -> nat {
    if cp<128 {1} else if cp<2048 {2} else if cp<65536 {3} else {4}
}

pub open spec fn lead_width(byte:u8) -> nat {
    if byte<128 {1} else if byte<224 {2} else if byte<240 {3} else {4}
}
pub open spec fn decoded_word(b:Seq<u8>) -> u32
    recommends valid_first_scalar(b),
{
    let w=lead_width(b[0]);
    if w==1 { b[0] as u32 }
    else if w==2 { (((b[0]&31u8) as u32)<<6) | ((b[1]&63u8) as u32) }
    else if w==3 { (((b[0]&15u8) as u32)<<12) | (((b[1]&63u8) as u32)<<6) | ((b[2]&63u8) as u32) }
    else { (((b[0]&7u8) as u32)<<18) | (((b[1]&63u8) as u32)<<12) | (((b[2]&63u8) as u32)<<6) | ((b[3]&63u8) as u32) }
}
pub proof fn byte_payload(b:Seq<u8>)
    requires valid_first_scalar(b),
    ensures decoded_word(b)==decode_first_scalar(b), lead_width(b[0])==length_of_first_scalar(b),
        1<=lead_width(b[0])<=b.len(),
{
    if b[0]<128 {
        let a=b[0];
        assert((a&127u8)==a) by(bit_vector) requires a<128u8;
    }
}

pub proof fn scalar_at(s:Seq<char>,i:int)
    requires 0<=i<s.len(),
    ensures ({
        let base=p::prefix_bytes(s,i) as int;
        let suffix=encode_utf8(s).skip(base);
        valid_utf8(suffix) && valid_first_scalar(suffix) && decode_first_scalar(suffix)==s[i] as u32
        && decoded_word(suffix)==s[i] as u32 && lead_width(suffix[0])==word_width(s[i] as u32)
        && length_of_first_scalar(suffix)==word_width(s[i] as u32)
        && base+length_of_first_scalar(suffix)==p::prefix_bytes(s,i+1)
    }),
{
    let xs=s.skip(i);
    assert(xs.len()>0 && xs[0]==s[i]);
    let left=s.take(i);
    assert(s =~= left+xs);
    encode_utf8_concat(left,xs);
    assert(encode_utf8(s).skip(p::prefix_bytes(s,i) as int) =~= encode_utf8(xs));
    encode_utf8_first_scalar(xs); encode_utf8_valid_utf8(xs); byte_payload(encode_utf8(xs));
    p::prefix_next(s,i);
}

pub open spec fn selected(s:Seq<char>) -> nat {
    if s.len()==0 { 0 }
    else if contraction(s)>0 {contraction(s)}
    else {
        let c=s[0];
        let skip=if !p::newline(c) && !p::letter(c) && !p::number(c) {1int} else {0int};
        let letters=run(s,skip,0);
        if letters.0>skip {letters.1}
        else if p::number(c) {word_width(c as u32)}
        else {
            let start=if c==' ' {1int} else {0int};
            let punct=run(s,start,1);
            if punct.0>start {run(s,punct.0,2).1}
            else {
                let white=run(s,0,3);
                if white.3>0 {white.3} else if white.0==0 {word_width(c as u32)}
                else if white.1<encode_utf8(s).len() && white.0>1 {white.2} else {white.1}
            }
        }
    }
}

pub proof fn selected_value(b:Seq<u8>)
    requires valid_utf8(b), b.len()>0,
    ensures selected(decode_utf8(b))==p::piece_model(b), 0<selected(decode_utf8(b))<=b.len(),
        is_char_boundary(b,selected(decode_utf8(b)) as int),
{
    let s=decode_utf8(b); decode_utf8_encode_utf8(b); decode_utf8_first_scalar(b);
    let c=s[0]; contraction_law(s);
    assert(s.take(0) =~= Seq::<char>::empty());
    p::prefix_next(s,0);p::prefix_properties(s,1);p::scalar_width(c);
    if p::contraction(s)>0 {
        p::prefix_properties(s,p::contraction(s));
    } else {
        let l=if !p::newline(c) && !p::letter(c) && !p::number(c) {1int} else {0int};
        run_law(s,l,0);
        let j=run(s,l,0).0;
        p::prefix_properties(s,j);
        if j<=l && !p::number(c) {
            let pstart=if c==' ' {1int} else {0int};
            run_law(s,pstart,1);
            let pend=run(s,pstart,1).0;
            if pend>pstart {
                run_law(s,pend,2);
                p::prefix_properties(s,run(s,pend,2).0);
            } else {
                run_law(s,0,3);
                let white=run(s,0,3);
                p::prefix_properties(s,white.0);
                if white.0>1 {p::prefix_properties(s,white.0-1);}
                p::last_newline_properties(s,0,white.0);
            }
        }
    }
}

// Substitute the linked selector for the piece_model premise at every BPE
// call of a complete ordinary segment. Boundary preservation makes each
// suffix a valid string for the following selection.
pub open spec fn observed_pieces(b:Seq<u8>,sc:nat,room:nat,t:Seq<crate::encode_driver_fold::Piece>) -> bool
    decreases t.len(),
{
    if t.len()==0 {b.len()==0} else {
        let step=t[0];
        b.len()>0 && step.bytes==selected(decode_utf8(b)) && step.ids.len()<=room
        && crate::tokenizer::verified_bpe::bpe_model(b.take(step.bytes as int),sc,room)==Ok(step.ids)
        && observed_pieces(b.skip(step.bytes as int),sc,(room-step.ids.len()) as nat,t.drop_first())
    }
}

pub proof fn encoder_plain_segment(b:Seq<u8>,sc:nat,room:nat,t:Seq<crate::encode_driver_fold::Piece>)
    requires valid_utf8(b), observed_pieces(b,sc,room,t),
    ensures crate::encode_driver_fold::native_pieces(b,sc,room,t),
        crate::tokenizer::verified_encode::plain_tokens(b,sc,room)==Ok(crate::encode_driver_fold::piece_ids(t)),
    decreases t.len(),
{
    if t.len()>0 {
        let step=t[0]; selected_value(b);valid_utf8_split(b,step.bytes as int);
        encoder_plain_segment(b.skip(step.bytes as int),sc,(room-step.ids.len()) as nat,t.drop_first());
    }
    crate::encode_driver_fold::piece_trace(b,sc,room,t);
}

pub proof fn encoder_piece_error(b:Seq<u8>,sc:nat,room:nat,err:crate::tokenizer::TokenizerError)
    requires valid_utf8(b), b.len()>0,
        crate::tokenizer::verified_bpe::bpe_model(b.take(selected(decode_utf8(b)) as int),sc,room)==Err(err),
    ensures crate::tokenizer::verified_encode::plain_tokens(b,sc,room)==Err(err),
{
    selected_value(b);
    crate::encode_driver_fold::piece_failure(b,sc,room,selected(decode_utf8(b)),err);
}
}
