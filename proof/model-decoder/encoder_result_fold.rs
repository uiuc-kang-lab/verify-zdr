// The ordinary encoder's candidate, lookahead, piece and token loops.
// None denotes a bounds trap; Some(Err(e)) is the physical error return.
use vstd::prelude::*;
use vstd::utf8::*;
use crate::tokenizer::{BASE_VOCABULARY,VOCABULARY,TokenizerError};
use crate::tokenizer::verified_tables::token_model;
use crate::tokenizer::verified_encode as e;
use crate::tokenizer::verified_bpe as bpe;
use crate::{encode_driver_fold as driver,piece_fold as piece,nfc_induction as nfc};

verus! {
pub type Return = Option<Result<Seq<u32>,TokenizerError>>;

#[verifier::opaque]
pub open spec fn added(b:Seq<u8>,id:u32)->Option<(u32,nat)>
    decreases VOCABULARY-id,
{
    if id>=VOCABULARY {None} else {
        match token_model(id) {
            Err(_)=>None,
            Ok(t)=>if 0<t.len()<=b.len()
                && (forall|j:int| 0<=j<t.len() ==> #[trigger] b[j]==t[j])
                && (t.len()==b.len() || b[t.len() as int]<128 || b[t.len() as int]>=192) {
                Some((id,t.len()))
            } else {added(b,(id+1) as u32)},
        }
    }
}

pub proof fn added_exact(b:Seq<u8>,id:u32)
    requires valid_utf8(b),
    ensures added(b,id)==e::added_search(b,id),
        match added(b,id) {Some((_,n))=>0<n<=b.len() && is_char_boundary(b,n as int),None=>true},
    decreases VOCABULARY-id,
{
    reveal(added); reveal(e::added_search);
    if id<VOCABULARY {
        match token_model(id) {
            Ok(t)=> {
                added_exact(b,(id+1) as u32);
                if t.len()>0 {driver::candidate_step(b,t,id);}
                if 0<t.len()<=b.len() {driver::byte_boundary(b,t.len() as int);}
            },
            Err(_)=>{},
        }
    }
}

pub open spec fn at(b:Seq<u8>)->Option<(u32,nat)> {
    if b.len()==0 || b[0]!=60 {None} else {added(b,BASE_VOCABULARY)}
}

#[verifier::opaque]
pub open spec fn next(b:Seq<u8>,i:int)->int
    decreases b.len()-i,
{
    if i>=b.len() {b.len() as int}
    else if i>=0 && b[i]==60 && at(b.skip(i)) is Some {i}
    else {next(b,i+1)}
}

pub proof fn next_exact(b:Seq<u8>,i:int)
    requires valid_utf8(b), 0<=i<=b.len(),
    ensures next(b,i)==e::next_added(b,i), i<=next(b,i)<=b.len(),is_char_boundary(b,next(b,i)),
    decreases b.len()-i,
{
    reveal(next);reveal(e::next_added);
    if i<b.len() {
        driver::lookahead_step(b,i);
        if b[i]==60 {
            driver::byte_boundary(b,i);
            valid_utf8_split(b,i); added_exact(b.skip(i),BASE_VOCABULARY);
        }
        if !(b[i]==60 && at(b.skip(i)) is Some) {next_exact(b,i+1);}
    } else {is_char_boundary_start_end_of_seq(b);}
}

pub open spec fn append(ids:Seq<u32>,tail:Return)->Return {
    match tail { None=>None, Some(Err(err))=>Some(Err(err)), Some(Ok(t))=>Some(Ok(ids+t)) }
}

#[verifier::opaque]
pub open spec fn plain(b:Seq<u8>,sc:nat,room:nat)->Return
    decreases b.len(),
{
    if b.len()==0 {Some(Ok(Seq::empty()))} else {
        let n=piece::selected(decode_utf8(b));
        if n==0 || n>b.len() {None} else {
            match bpe::bpe_model(b.take(n as int),sc,room) {
                Err(err)=>Some(Err(err)), Ok(ids)=>if ids.len()>room {None} else {
                    append(ids,plain(b.skip(n as int),sc,(room-ids.len()) as nat))
                },
            }
        }
    }
}

pub proof fn plain_exact(b:Seq<u8>,sc:nat,room:nat)
    requires valid_utf8(b),
    ensures plain(b,sc,room)==Some(e::plain_tokens(b,sc,room)),
        match plain(b,sc,room) { Some(Ok(ids))=>ids.len()<=room,_=>true },
    decreases b.len(),
{
    reveal(plain);e::plain_tokens_equation(b,sc,room);
    if b.len()>0 {
        piece::selected_value(b);let n=piece::selected(decode_utf8(b));
        valid_utf8_split(b,n as int);
        if let Ok(ids)=bpe::bpe_model(b.take(n as int),sc,room) {
            plain_exact(b.skip(n as int),sc,(room-ids.len()) as nat);
        }
    }
}

#[verifier::opaque]
pub open spec fn segments(b:Seq<u8>,sc:nat,room:nat)->Return
    decreases b.len(),
{
    if b.len()==0 {Some(Ok(Seq::empty()))} else {
        match at(b) {
            Some((id,n))=>if n==0 || n>b.len() {None}
                else if room==0 {Some(Err(TokenizerError::OutputTooSmall))}
                else {append(seq![id],segments(b.skip(n as int),sc,(room-1) as nat))},
            None=>{
                let j=next(b,1);
                if j<=0 || j>b.len() {None} else {
                    match plain(b.take(j),sc,room) {
                        None=>None, Some(Err(err))=>Some(Err(err)),
                        Some(Ok(ids))=>if ids.len()>room {None}
                            else {append(ids,segments(b.skip(j),sc,(room-ids.len()) as nat))},
                    }
                }
            },
        }
    }
}

pub proof fn segments_exact(b:Seq<u8>,sc:nat,room:nat)
    requires valid_utf8(b),
    ensures segments(b,sc,room)==Some(e::encode_tokens(b,sc,room)),
        match segments(b,sc,room) {Some(Ok(ids))=>ids.len()<=room,_=>true},
    decreases b.len(),
{
    reveal(segments);e::encode_tokens_equation(b,sc,room);
    if b.len()>0 {
        added_exact(b,BASE_VOCABULARY);
        match at(b) {
            Some((_,n))=>if room>0 {
                valid_utf8_split(b,n as int);segments_exact(b.skip(n as int),sc,(room-1) as nat);
            },
            None=>{
                next_exact(b,1);let j=next(b,1);valid_utf8_split(b,j);
                plain_exact(b.take(j),sc,room);
                if let Some(Ok(ids))=plain(b.take(j),sc,room) {
                    segments_exact(b.skip(j),sc,(room-ids.len()) as nat);
                }
            },
        }
    }
}

pub proof fn output_fits(words:Seq<u32>,i:int,start:Seq<u8>,cap:nat)
    requires 0<=i<=words.len(),start.len()<=cap,
    ensures match nfc::output(words,i,start,cap) {Ok(bytes)=>bytes.len()<=cap,Err(_)=>true},
    decreases words.len()-i,
{
    if i<words.len() && is_scalar(words[i]) && encode_scalar(words[i]).len()<=cap-start.len() {
        output_fits(words,i+1,start+encode_scalar(words[i]),cap);
    }
}

pub open spec fn result(text:Seq<u8>,oc:nat,sc:nat,nc:nat)->Return {
    match nfc::native(text,sc,nc) {
        Err(e)=>Some(Err(e)),
        Ok(bytes)=>if bytes.len()>nc {None}
            else if !valid_utf8(bytes) {Some(Err(TokenizerError::InvalidToken))}
            else {segments(bytes,sc,oc)},
    }
}

pub proof fn public_result(text:Seq<u8>,oc:nat,sc:nat,nc:nat)
    requires valid_utf8(text),
    ensures result(text,oc,sc,nc)==Some(e::encode_model(text,oc,sc,nc)),
        match result(text,oc,sc,nc) {Some(Ok(ids))=>ids.len()<=oc,_=>true},
{
    nfc::normalize_matches(text,sc,nc);
    match nfc::split(decode_utf8(text),Seq::empty(),sc) {
        Err(_)=>{},Ok(words)=>{
            output_fits(nfc::compact(words,0,Seq::empty(),None,0),0,Seq::empty(),nc);
            if let Ok(bytes)=nfc::native(text,sc,nc) {segments_exact(bytes,sc,oc);}
        },
    }
}

// The producer supplies no system message. The public ABI can also receive
// a valid system string, subject to its own template and input bounds.
pub proof fn formatted_prompt(system:Option<Seq<u8>>,user:Seq<u8>)
    requires valid_utf8(user), match system {Some(s)=>valid_utf8(s),None=>true},
    ensures ({
        let prompt=crate::tokenizer::verified_format::format_bytes(system,user);
        let r=result(prompt,2048,131072,131072);
        r==Some(e::encode_model(prompt,2048,131072,131072))
            && match r {Some(Ok(ids))=>ids.len()<=2048,_=>true}
            && prompt.len()==user.len()+match system {Some(s)=>s.len()+99,None=>69}
    }),
{
    crate::chat_format_utf8::accepted_template_is_utf8(system,user);
    public_result(crate::tokenizer::verified_format::format_bytes(system,user),2048,131072,131072);
    match system {Some(_)=>{},None=>{}}
}
}
