// The mathematical induction for the linked normalizer's machine transitions.
use crate::tokenizer::{TokenizerError, verified_normalization as n, verified_core as t};
use vstd::prelude::*;
use vstd::utf8 as u;

verus! {
pub proof fn consume_scalar(bytes:Seq<u8>)
    requires u::valid_utf8(bytes),bytes.len()>0,
    ensures ({
        let chars=u::decode_utf8(bytes);
        let cp=chars[0] as u32;let k=u::encode_scalar(cp).len() as int;
        &&& u::is_scalar(cp) && 1<=k<=4 && k<=bytes.len()
        &&& bytes.take(k)==u::encode_scalar(cp)
        &&& u::valid_utf8(bytes.skip(k))
        &&& u::decode_utf8(bytes.skip(k))==chars.drop_first()
    }),
{
    u::decode_utf8_first_scalar(bytes);
    let ch=u::decode_first_scalar(bytes) as char;
    u::char_is_scalar(ch);
    let n=u::length_of_first_scalar(bytes) as int;
    assert(u::take_first_scalar(bytes).len()==n);
    assert(u::decode_utf8(bytes).drop_first() =~= u::decode_utf8(bytes.skip(n)));
}

pub proof fn scalar_bytes(cp:u32)
    requires u::is_scalar(cp),
    ensures u::encode_scalar(cp)==if cp<128 {seq![(cp&127) as u8]}
        else if cp<2048 {seq![(0xc0u8|(((cp>>6)&31) as u8)),(0x80u8|((cp&63) as u8))]}
        else if cp<=0xffff {seq![(0xe0u8|(((cp>>12)&15) as u8)),(0x80u8|(((cp>>6)&63) as u8)),(0x80u8|((cp&63) as u8))]}
        else {seq![(0xf0u8|(((cp>>18)&7) as u8)),(0x80u8|(((cp>>12)&63) as u8)),(0x80u8|(((cp>>6)&63) as u8)),(0x80u8|((cp&63) as u8))]},
{
    if cp<128 {assert(cp&127==cp) by(bit_vector) requires cp<128;}
}

pub proof fn search_domain(table:Seq<u8>,stride:int,left:u32,right:u32,lo:int,hi:int)
    requires 0<=lo<hi, stride>=2,
    ensures ({
        let k=lo+(hi-lo)/2; let row=k*stride;
        let a=t::word_value(table,row);let b=t::word_value(table,row+1);
        t::pair_search(table,stride,left,right,lo,hi)==
            if a<left || (a==left && b<right) { t::pair_search(table,stride,left,right,k+1,hi) }
            else if a>left || (a==left && b>right) { t::pair_search(table,stride,left,right,lo,k) }
            else {Some(row)}
    }), {reveal(t::pair_search);}

pub open spec fn scan(xs:Seq<u32>,cp:u32,at:int)->int decreases at {
    if at<=0 {at} else if n::combining_value(cp)>0 && n::combining_value(xs[at-1])>n::combining_value(cp) {
        scan(xs,cp,at-1)
    } else {at}
}
pub proof fn scan_matches(xs:Seq<u32>,cp:u32,i:int)
    requires 0<=i<=xs.len(),
    ensures scan(xs,cp,i)==n::insertion_at(xs,cp,i),0<=scan(xs,cp,i)<=i,
    decreases i,
{
    reveal(n::insertion_at);
    if i>0 {scan_matches(xs,cp,i-1);}
}
pub open spec fn sliding(xs:Seq<u32>,s:Seq<u32>,pos:int)->bool{
    &&& s.len()==xs.len()+1 && 0<=pos<=xs.len()
    &&& forall|j:int| 0<=j<pos ==> #[trigger] s[j]==xs[j]
    &&& forall|j:int| pos<j<=xs.len() ==> #[trigger] s[j]==xs[j-1]
}
pub proof fn overlap_step(xs:Seq<u32>,s:Seq<u32>,pos:int)
    requires sliding(xs,s,pos),pos>0,
    ensures sliding(xs,s.update(pos,s[pos-1]),pos-1),
{}
pub proof fn insertion_result(xs:Seq<u32>,s:Seq<u32>,cp:u32,i:int)
    requires sliding(xs,s,i),i==scan(xs,cp,xs.len() as int),
    ensures s.update(i,cp)==n::insert_value(xs,cp),
{
    scan_matches(xs,cp,xs.len() as int);
    assert(s.update(i,cp) =~= xs.take(i)+seq![cp]+xs.skip(i));
}

pub open spec fn insert_parts(xs:Seq<u32>,ps:Seq<u32>,i:nat)->Seq<u32>
    decreases i,
{
    if i==0 {xs} else {
        let prev=insert_parts(xs,ps,(i-1) as nat);
        let cp=ps[i-1];let j=scan(prev,cp,prev.len() as int);
        prev.take(j)+seq![cp]+prev.skip(j)
    }
}
pub proof fn parts_match(xs:Seq<u32>,ps:Seq<u32>,i:nat)
    requires i<=ps.len(),
    ensures insert_parts(xs,ps,i)==n::insert_many(xs,ps,i),insert_parts(xs,ps,i).len()==xs.len()+i,
    decreases i,
{
    reveal(n::insert_many);
    if i>0 {let k=(i-1) as nat;parts_match(xs,ps,k);let prev=insert_parts(xs,ps,k);
        scan_matches(prev,ps[k as int],prev.len() as int);}
}

pub open spec fn split(text:Seq<char>,xs:Seq<u32>,cap:nat)->Result<Seq<u32>,TokenizerError>
    decreases text.len(),
{
    if text.len()==0 {Ok(xs)}else {match n::decomposition_value(text[0] as u32) {
        Err(e)=>Err(e),Ok(ps)=>if ps.len()>cap-xs.len(){Err(TokenizerError::ScratchTooSmall)}
            else {split(text.drop_first(),insert_parts(xs,ps,ps.len()),cap)}
    }}
}
pub proof fn split_matches(text:Seq<char>,xs:Seq<u32>,cap:nat)
    requires xs.len()<=cap,
    ensures split(text,xs,cap)==n::decompose_from(text,xs,cap),
    decreases text.len(),
{
    reveal(n::decompose_from);
    if text.len()>0 {
        match n::decomposition_value(text[0] as u32) {Ok(ps)=>if xs.len()+ps.len()<=cap {
            parts_match(xs,ps,ps.len());split_matches(text.drop_first(),insert_parts(xs,ps,ps.len()),cap);
        },Err(_)=>{}}
    }
}

pub open spec fn next(xs:Seq<u32>,cp:u32,start:Option<int>,prev:u32)->(Seq<u32>,Option<int>,u32) {
    let cc=n::combining_value(cp);
    let match_value=match start {
        Some(i)=>if prev==0 || prev<cc {n::compose_value(xs[i],cp)}else{None},
        None=>None,
    };
    match (start,match_value) {
        (Some(i),Some(v))=>(xs.update(i,v),Some(i),prev),
        _=>(xs.push(cp),if cc==0 {Some(xs.len() as int)}else{start},cc)
    }
}
pub proof fn next_matches(xs:Seq<u32>,cp:u32,start:Option<int>,prev:u32)
    ensures next(xs,cp,start,prev)==n::compose_step(xs,cp,start,prev),
{
    match start {Some(i)=>{match n::compose_value(xs[i],cp){Some(_)=>{},None=>{}}},None=>{}}
}

pub open spec fn compact(input:Seq<u32>,i:int,xs:Seq<u32>,start:Option<int>,prev:u32)->Seq<u32>
    decreases input.len()-i,
{
    if i>=input.len(){xs}else{let s=next(xs,input[i],start,prev);compact(input,i+1,s.0,s.1,s.2)}
}
pub proof fn compact_matches(input:Seq<u32>,i:int,xs:Seq<u32>,start:Option<int>,prev:u32)
    requires 0<=i<=input.len(), xs.len()<=i, match start { Some(j)=>0<=j<xs.len(),None=>true },
    ensures compact(input,i,xs,start,prev)==n::compose_from(input,i,xs,start,prev),
    decreases input.len()-i,
{
    reveal(n::compose_from);
    if i<input.len(){next_matches(xs,input[i],start,prev);let v=next(xs,input[i],start,prev);
        match start {Some(j)=>{match n::compose_value(xs[j],input[i]){Some(_)=>{},None=>{}}},None=>{}}
        compact_matches(input,i+1,v.0,v.1,v.2);
    }
}

pub open spec fn output(input:Seq<u32>,i:int,prior:Seq<u8>,cap:nat)->Result<Seq<u8>,TokenizerError>
    decreases input.len()-i,
{
    if i>=input.len(){Ok(prior)}else{
        let cp=input[i];let bytes=u::encode_scalar(cp);
        if !u::is_scalar(cp){Err(TokenizerError::InvalidToken)}else if bytes.len()>cap-prior.len(){Err(TokenizerError::NormalizationTooSmall)}
        else{output(input,i+1,prior+bytes,cap)}
    }
}
pub proof fn output_matches(input:Seq<u32>,i:int,prior:Seq<u8>,cap:nat)
    requires 0<=i<=input.len(),prior.len()<=cap,
    ensures output(input,i,prior,cap)==n::encode_from(input,i,prior,cap),
    decreases input.len()-i,
{
    reveal(n::encode_from);
    if i<input.len() && u::is_scalar(input[i]) {let b=u::encode_scalar(input[i]);if b.len()<=cap-prior.len(){output_matches(input,i+1,prior+b,cap);}}
}

pub proof fn output_utf8(input:Seq<u32>,i:int,prior:Seq<u8>,cap:nat)
    requires 0<=i<=input.len(),u::valid_utf8(prior),
    ensures match output(input,i,prior,cap) {Ok(bytes)=>u::valid_utf8(bytes),Err(_)=>true},
    decreases input.len()-i,
{
    if i<input.len() && u::is_scalar(input[i]){
        let cp=input[i];let b=u::encode_scalar(cp);
        if b.len()<=cap-prior.len(){
            let ch=cp as char;
            assert(ch as u32==cp);
            u::encode_utf8_valid_utf8(seq![ch]);
            assert(seq![ch].drop_first() =~= Seq::<char>::empty());
            u::encode_utf8_push(Seq::empty(),ch);
            assert(Seq::<char>::empty().push(ch) =~= seq![ch]);
            assert(u::encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
            assert(Seq::<u8>::empty()+b =~= b);
            assert(u::encode_utf8(seq![ch])==b);
            u::valid_utf8_concat(prior,b);
            output_utf8(input,i+1,prior+b,cap);
        }
    }
}

pub open spec fn native(text:Seq<u8>,sc:nat,oc:nat)->Result<Seq<u8>,TokenizerError>{
    match split(u::decode_utf8(text),Seq::empty(),sc) {
        Err(e)=>Err(e),Ok(words)=>output(compact(words,0,Seq::empty(),None,0),0,Seq::empty(),oc),
    }
}
pub proof fn normalize_matches(text:Seq<u8>,sc:nat,oc:nat)
    requires u::valid_utf8(text),
    ensures native(text,sc,oc)==n::normalize_model(text,sc,oc),
        match n::normalize_model(text,sc,oc) {Ok(bytes)=>u::valid_utf8(bytes),Err(_)=>true},
{
    split_matches(u::decode_utf8(text),Seq::empty(),sc);
    match split(u::decode_utf8(text),Seq::empty(),sc){Err(_)=>{},Ok(words)=>{
        output_utf8(n::compose_model(words),0,Seq::empty(),oc);
        compact_matches(words,0,Seq::empty(),None,0);output_matches(n::compose_model(words),0,Seq::empty(),oc);
    }}
}
}
