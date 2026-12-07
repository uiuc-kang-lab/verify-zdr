// Relate a completed native piece/segment trace to the actual tokenizer equations.
// A piece records the length chosen on this suffix and the physical BPE result.
use vstd::prelude::*;
use crate::tokenizer::TokenizerError;
use crate::tokenizer::verified_encode as e;
use crate::tokenizer::verified_bpe::bpe_model;
use crate::tokenizer::verified_pieces::piece_model;
use crate::tokenizer::verified_normalization::normalize_model;
use vstd::utf8::*;
use crate::tokenizer::{verified_tables::token_model, VOCABULARY};

verus! {
// Both inlined comparisons stop at a mismatch, a short suffix or this
// boundary test. A byte equal to '<' always begins a scalar on valid input.
pub proof fn byte_boundary(b:Seq<u8>, j:int)
    requires valid_utf8(b), 0<=j<=b.len(),
    ensures is_char_boundary(b,j) == (j==b.len() || b[j]<128 || b[j]>=192),
{
    if j==b.len() {is_char_boundary_start_end_of_seq(b);}
    else {is_char_boundary_iff_not_is_continuation_byte(b,j);}
}

pub proof fn candidate_step(b:Seq<u8>, token:Seq<u8>, id:u32)
    requires valid_utf8(b), id<VOCABULARY, token_model(id)==Ok(token), token.len()>0,
    ensures e::added_search(b,id)==if token.len()<=b.len()
            && (forall|j:int| 0<=j<token.len() ==> #[trigger] b[j]==token[j])
            && (token.len()==b.len() || b[token.len() as int]<128 || b[token.len() as int]>=192) {
        Some((id,token.len()))
    } else { e::added_search(b,(id+1) as u32) },
{
    reveal(e::added_search);
    if token.len()<=b.len() {
        byte_boundary(b,token.len() as int);
        if forall|j:int| 0<=j<token.len() ==> #[trigger] b[j]==token[j] {
            assert(b.take(token.len() as int) =~= token);
        } else if e::prefix(b,token) {
            assert forall|j:int| 0<=j<token.len() implies #[trigger] b[j]==token[j] by {
                assert(b.take(token.len() as int)[j]==b[j]);
            }
        }
    }
}

pub proof fn lookahead_step(b:Seq<u8>, at:int)
    requires valid_utf8(b), 0<=at<b.len(),
    ensures e::next_added(b,at)==if b[at]==60 && e::added_model(b.skip(at)) is Some { at }
        else {e::next_added(b,at+1)},
{ reveal(e::next_added); byte_boundary(b,at); }

pub struct Piece { pub bytes: nat, pub ids: Seq<u32> }
pub struct Segment { pub bytes: nat, pub ids: Seq<u32>, pub pieces: Option<Seq<Piece>> }

pub open spec fn piece_ids(t:Seq<Piece>) -> Seq<u32>
    decreases t.len(),
{ if t.len()==0 { Seq::empty() } else { t[0].ids + piece_ids(t.drop_first()) } }

pub open spec fn native_pieces(b:Seq<u8>, sc:nat, remaining:nat, t:Seq<Piece>) -> bool
    decreases t.len(),
{
    if t.len()==0 { b.len()==0 }
    else {
        let p=t[0];
        0 < p.bytes <= b.len() && p.ids.len() <= remaining
        && piece_model(b) == p.bytes
        && bpe_model(b.take(p.bytes as int), sc, remaining) == Ok(p.ids)
        && native_pieces(b.skip(p.bytes as int),sc,(remaining-p.ids.len()) as nat,t.drop_first())
    }
}

pub proof fn piece_trace(b:Seq<u8>, sc:nat, remaining:nat, t:Seq<Piece>)
    requires native_pieces(b,sc,remaining,t),
    ensures e::plain_tokens(b,sc,remaining)==Ok(piece_ids(t)), piece_ids(t).len()<=remaining,
    decreases t.len(),
{
    e::plain_tokens_equation(b,sc,remaining);
    if t.len()>0 {
        let p=t[0];
        piece_trace(b.skip(p.bytes as int),sc,(remaining-p.ids.len()) as nat,t.drop_first());
    }
}

pub open spec fn segment_ids(t:Seq<Segment>) -> Seq<u32>
    decreases t.len(),
{ if t.len()==0 { Seq::empty() } else { t[0].ids + segment_ids(t.drop_first()) } }

pub open spec fn native_segments(b:Seq<u8>,sc:nat,remaining:nat,t:Seq<Segment>) -> bool
    decreases t.len(),
{
    if t.len()==0 {b.len()==0}
    else {
        let s=t[0];
        0<s.bytes<=b.len() && s.ids.len()<=remaining
        && (match s.pieces {
            None => s.ids.len()==1 && e::added_model(b)==Some((s.ids[0],s.bytes)),
            Some(p) => e::added_model(b) is None && e::next_added(b,1)==s.bytes
                && native_pieces(b.take(s.bytes as int),sc,remaining,p) && s.ids==piece_ids(p),
        })
        && native_segments(b.skip(s.bytes as int),sc,(remaining-s.ids.len()) as nat,t.drop_first())
    }
}

pub proof fn segment_trace(b:Seq<u8>,sc:nat,remaining:nat,t:Seq<Segment>)
    requires native_segments(b,sc,remaining,t),
    ensures e::encode_tokens(b,sc,remaining)==Ok(segment_ids(t)), segment_ids(t).len()<=remaining,
    decreases t.len(),
{
    e::encode_tokens_equation(b,sc,remaining);
    if t.len()>0 {
        let s=t[0];
        match s.pieces {
            Some(p) => {piece_trace(b.take(s.bytes as int),sc,remaining,p);}
            None => {assert(s.ids =~= seq![s.ids[0]]);}
        }
        segment_trace(b.skip(s.bytes as int),sc,(remaining-s.ids.len()) as nat,t.drop_first());
    }
}

pub proof fn public_success(text:Seq<u8>,norm:Seq<u8>,sc:nat,nc:nat,oc:nat,t:Seq<Segment>)
    requires normalize_model(text,sc,nc)==Ok(norm), valid_utf8(norm), native_segments(norm,sc,oc,t),
    ensures e::encode_model(text,oc,sc,nc)==Ok(segment_ids(t)), segment_ids(t).len()<=oc,
{segment_trace(norm,sc,oc,t);}

pub proof fn piece_failure(b:Seq<u8>,sc:nat,room:nat,n:nat,err:TokenizerError)
    requires 0<n<=b.len(), piece_model(b)==n, bpe_model(b.take(n as int),sc,room)==Err(err),
    ensures e::plain_tokens(b,sc,room)==Err(err),
{e::plain_tokens_equation(b,sc,room);}

pub proof fn segment_failure(b:Seq<u8>,sc:nat,room:nat,n:nat,err:TokenizerError)
    requires 0<n<=b.len(), e::added_model(b) is None, e::next_added(b,1)==n,
        e::plain_tokens(b.take(n as int),sc,room)==Err(err),
    ensures e::encode_tokens(b,sc,room)==Err(err),
{e::encode_tokens_equation(b,sc,room);}
}
