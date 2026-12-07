//! Bound the text emitted by the linked V3 tokenizer, including UTF-8 repair.
use confined_inference::tokenizer::{verified_decode as d,verified_tables as tables,VOCABULARY};
use vstd::prelude::*;

verus! {
// After E2, 80 extends a pending three-byte scalar without emitting
// anything or increasing the reserve. This covers the long em-dash token.
pub open spec fn charge(s:Seq<u8>,i:int)->nat {
    if i>0 && s[i-1]==0xe2 && s[i]==0x80 {0}
    else if s[i]<128 {1} else {3}
}
pub open spec fn cost(s:Seq<u8>,n:nat)->nat decreases n {
    if n==0 {0} else {cost(s,(n-1) as nat)+charge(s,n-1)}
}
pub open spec fn table_bound()->bool {
    forall|id:u32| match #[trigger] tables::token_model(id) {
        Ok(s)=>cost(s,s.len())<=128,Err(_)=>true,
    }
}
pub open spec fn complete_table()->bool {
    forall|id:u32| id<VOCABULARY ==> (#[trigger] tables::token_model(id)).is_ok()
}
pub fn check_table()->(ok:bool) ensures ok ==> table_bound() && complete_table() {
    let mut id=0u32;
    while id<VOCABULARY
        invariant id<=VOCABULARY,forall|j:u32| j<id ==> match #[trigger] tables::token_model(j) {
            Ok(s)=>cost(s,s.len())<=128,Err(_)=>false,
        }, decreases VOCABULARY-id,
    {
        let s=match tables::token_bytes(id) {Ok(s)=>s,Err(_)=>return false};
        let mut i=0usize;let mut total=0u32;
        while i<s.len()
            invariant i<=s.len(),total<=128,total==cost(s@,i as nat), decreases s.len()-i,
        {
            total+=if i>0 && s[i-1]==0xe2 && s[i]==0x80 {0} else if s[i]<128 {1} else {3};
            if total>128 {return false;}
            assert(cost(s@,i as nat+1)==cost(s@,i as nat)+charge(s@,i as int));
            i+=1;
        }
        id+=1;
    }
    assert forall|j:u32| match #[trigger] tables::token_model(j) {
        Ok(s)=>cost(s,s.len())<=128,Err(_)=>true,
    } by {if j>=id {assert(tables::token_model(j).is_err());}}
    true
}

pub open spec fn reserve(p:Seq<u8>)->nat {if p.len()==0 {0} else {3}}
pub open spec fn valid(p:Seq<u8>)->bool {p.len()==0 || p.len()<d::width(p[0])<=4}

proof fn feed(p:Seq<u8>,s:Seq<u8>,cap:nat,n:nat)
    requires valid(p),n<=s.len(),
    ensures reserve(p)+cost(s,n)<=cap ==> d::feed_prefix(p,s,cap,n).is_ok(),
        d::feed_prefix(p,s,cap,n) matches Ok((q,out)) ==> valid(q)
        && out.len()+reserve(q)<=reserve(p)+cost(s,n)
        && (n>0 && s[n-1]==0xe2 ==> q==seq![0xe2u8]),
    decreases n
{
    reveal(d::feed_prefix);
    if n>0 {
        let i=(n-1) as nat;feed(p,s,cap,i);
        if let Ok((prev,_))=d::feed_prefix(p,s,cap,i) {
            let b=s[i as int];let (q,bytes)=d::byte_step(prev,b);
            if prev.len()>0 && d::continuation(prev[0],prev.len(),b) {
                assert(b>=128);assert(prev.push(b)[0]==prev[0]);
            }
            if i>0 && s[i-1]==0xe2 && b==0x80 {assert(prev==seq![0xe2u8]);}
            assert(bytes.len()+reserve(q)<=reserve(prev)+charge(s,i as int));
        }
    }
}

pub open spec fn valid_ids(tokens:Seq<u32>,n:nat)->bool
    recommends n<=tokens.len(), decreases n,
{
    n==0 || (tokens[n-1]<VOCABULARY && valid_ids(tokens,(n-1) as nat))
}

proof fn prefix(tokens:Seq<u32>,cap:nat,n:nat)
    requires table_bound(),n<=tokens.len(),
    ensures complete_table() && 128*n<=cap ==>
            d::text_prefix(tokens,true,cap,n).is_ok()==valid_ids(tokens,n),
        d::text_prefix(tokens,true,cap,n) matches Ok((q,out)) ==> valid(q)
        && out.len()+reserve(q)<=128*n,
    decreases n
{
    reveal(d::text_prefix);
    if n>0 {
        let i=(n-1) as nat;prefix(tokens,cap,i);
        if let Ok((p,out))=d::text_prefix(tokens,true,cap,i) {
            let id=tokens[i as int];
            if !tables::special(id) {
                if let Ok(s)=tables::token_model(id) {feed(p,s,(cap-out.len()) as nat,s.len());}
            }
        }
    }
}
pub proof fn decoded(tokens:Seq<u32>,cap:nat,out:Seq<u8>)
    requires table_bound(),d::decode_model(tokens,true,cap)==Ok(out),
    ensures out.len()<=128*tokens.len()
{
    prefix(tokens,cap,tokens.len());
    if let Ok((p,bytes))=d::text_prefix(tokens,true,cap,tokens.len()) {
        if let Ok(tail)=d::finish_model(p,(cap-bytes.len()) as nat) {
            assert(tail.len()==reserve(p));assert(out==bytes+tail);
        }
    }
}
// With room for two 128-byte contributions, the actual output-capacity
// check cannot fail. Only a missing token can defeat a canonical record.
pub proof fn delivery(tokens:Seq<u32>,cap:nat)
    requires table_bound(),complete_table(),128*tokens.len()<=cap,
    ensures d::decode_model(tokens,true,cap).is_ok()==valid_ids(tokens,tokens.len()),
        d::decode_model(tokens,true,cap)!=Err(confined_inference::tokenizer::TokenizerError::OutputTooSmall),
{
    prefix(tokens,cap,tokens.len());
    if !valid_ids(tokens,tokens.len()) {
        first_missing(tokens,cap,tokens.len());
    }
}

proof fn first_missing(tokens:Seq<u32>,cap:nat,n:nat)
    requires table_bound(),complete_table(),n<=tokens.len(),128*n<=cap,!valid_ids(tokens,n),
    ensures d::text_prefix(tokens,true,cap,n)==Err(confined_inference::tokenizer::TokenizerError::InvalidToken),
    decreases n,
{
    reveal(d::text_prefix);
    let i=(n-1) as nat;
    if !valid_ids(tokens,i) { first_missing(tokens,cap,i); }
    else { prefix(tokens,cap,i); }
}

// Increasing the capacity after a successful feed leaves both its pending
// state and its emitted bytes unchanged.
proof fn grow_feed(p:Seq<u8>,s:Seq<u8>,small:nat,large:nat,n:nat)
    requires small<=large,n<=s.len(),d::feed_prefix(p,s,small,n).is_ok(),
    ensures d::feed_prefix(p,s,small,n)==d::feed_prefix(p,s,large,n),
    decreases n,
{
    reveal(d::feed_prefix);
    if n>0 { grow_feed(p,s,small,large,(n-1) as nat); }
}
proof fn grow_prefix(ids:Seq<u32>,small:nat,large:nat,n:nat)
    requires table_bound(),128*n<=small<=large,n<=ids.len(),d::text_prefix(ids,true,small,n).is_ok(),
    ensures d::text_prefix(ids,true,small,n)==d::text_prefix(ids,true,large,n),
    decreases n,
{
    reveal(d::text_prefix);
    if n>0 {
        let i=(n-1) as nat;
        grow_prefix(ids,small,large,i);
        prefix(ids,small,i);
        let (p,out)=d::text_prefix(ids,true,small,i).unwrap();
        if !tables::special(ids[i as int]) {
            let bytes=tables::token_model(ids[i as int]).unwrap();
            grow_feed(p,bytes,(small-out.len()) as nat,(large-out.len()) as nat,bytes.len());
        }
    }
}

pub proof fn equal_capacity(ids:Seq<u32>,small:nat,large:nat)
    requires table_bound(),complete_table(),128*ids.len()<=small<=large,
    ensures d::decode_model(ids,true,small)==d::decode_model(ids,true,large),
{
    delivery(ids,small);
    delivery(ids,large);
    if valid_ids(ids,ids.len()) {
        grow_prefix(ids,small,large,ids.len());
    } else {
        first_missing(ids,small,ids.len());
        first_missing(ids,large,ids.len());
    }
}

}
