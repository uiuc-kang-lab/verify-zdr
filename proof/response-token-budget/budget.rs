//! Byte-length accounting for the selected production tokenizer.
use confined_inference::tokenizer::{verified_decode as d, verified_tables as tables};
use vstd::prelude::*;

verus! {

pub open spec fn octet_cost(b: u8) -> nat { if b < 128 { 1 } else { 3 } }

pub open spec fn cost(bytes: Seq<u8>, n: nat) -> nat
    recommends n <= bytes.len(),
    decreases n,
{
    if n == 0 { 0 } else { cost(bytes,(n-1) as nat) + octet_cost(bytes[n-1]) }
}

pub open spec fn table_bound() -> bool {
    forall|id:u32| match #[trigger] tables::token_model(id) {
        Ok(bytes) => cost(bytes,bytes.len()) <= 144,
        Err(_) => true,
    }
}

/// Run offline on the linked production tables. A true return certifies the
/// universal premise of decoded_length, including IDs outside the vocabulary.
pub fn validate_table() -> (ok: bool)
    ensures ok ==> table_bound(),
{
    let mut id=0u32;
    while id < confined_inference::tokenizer::VOCABULARY
        invariant id <= confined_inference::tokenizer::VOCABULARY,
            forall|j:u32| j<id ==> match #[trigger] tables::token_model(j) {
                Ok(b) => cost(b,b.len())<=144, Err(_) => false,
            },
        decreases confined_inference::tokenizer::VOCABULARY-id,
    {
        let bytes=match tables::token_bytes(id) { Ok(b)=>b, Err(_)=>return false };
        let mut i=0usize;
        let mut total=0u32;
        while i<bytes.len()
            invariant i<=bytes.len(), total<=144, total==cost(bytes@,i as nat),
            decreases bytes.len()-i,
        {
            let byte=bytes[i];
            total+=if byte<128 {1} else {3};
            if total>144 {return false;}
            assert(cost(bytes@,i as nat+1)==cost(bytes@,i as nat)+octet_cost(byte));
            i+=1;
        }
        id+=1;
    }
    assert forall|j:u32| match #[trigger] tables::token_model(j) {
        Ok(b) => cost(b,b.len())<=144, Err(_) => true,
    } by { if j>=id { assert(tables::token_model(j).is_err()); } }
    true
}

// A pending UTF-8 prefix may still cost one three-byte replacement at the end.
pub open spec fn reserve(p: Seq<u8>) -> nat { if p.len() == 0 { 0 } else { 3 } }

pub open spec fn bounded_pending(p: Seq<u8>) -> bool {
    p.len()==0 || p.len()<d::width(p[0])<=4
}

proof fn step(p: Seq<u8>, b: u8)
    requires bounded_pending(p),
    ensures ({
        let (q,bytes)=d::byte_step(p,b);
        &&& bounded_pending(q)
        &&& bytes.len()+reserve(q) <= reserve(p)+octet_cost(b)
    }),
{
    if p.len()>0 && d::continuation(p[0],p.len(),b) {
        assert(b>=128);
        assert(p.push(b)[0]==p[0]);
    }
}

proof fn feed(p:Seq<u8>, bytes:Seq<u8>, cap:nat, n:nat)
    requires bounded_pending(p), n<=bytes.len(),
    ensures d::feed_prefix(p,bytes,cap,n) matches Ok((q,out)) ==> bounded_pending(q)
        && out.len()+reserve(q)<=reserve(p)+cost(bytes,n),
    decreases n,
{
    reveal(d::feed_prefix);
    if n>0 {
        let i=(n-1) as nat;
        feed(p,bytes,cap,i);
        if let Ok((before,_))=d::feed_prefix(p,bytes,cap,i) {
            step(before,bytes[i as int]);
        }
    }
}

proof fn token(p:Seq<u8>, id:u32, skip:bool, cap:nat)
    requires table_bound(), bounded_pending(p),
    ensures d::push_model(p,id,skip,cap) matches Ok((q,out)) ==> bounded_pending(q)
        && out.len()+reserve(q)<=reserve(p)+144,
{
    if !(skip && tables::special(id)) {
        if let Ok(bytes)=tables::token_model(id) {
            feed(p,bytes,cap,bytes.len());
        }
    }
}

proof fn prefix(tokens:Seq<u32>, skip:bool, cap:nat, n:nat)
    requires table_bound(), n<=tokens.len(),
    ensures d::text_prefix(tokens,skip,cap,n) matches Ok((p,out)) ==> bounded_pending(p)
        && out.len()+reserve(p)<=144*n,
    decreases n,
{
    reveal(d::text_prefix);
    if n>0 {
        let i=(n-1) as nat;
        prefix(tokens,skip,cap,i);
        if let Ok((p,out))=d::text_prefix(tokens,skip,cap,i) {
            token(p,tokens[i as int],skip,(cap-out.len()) as nat);
        }
    }
}

pub proof fn decoded_length(tokens: Seq<u32>, skip: bool, cap: nat, body: Seq<u8>)
    requires table_bound(), d::decode_model(tokens,skip,cap)==Ok(body),
    ensures body.len() <= 144*tokens.len(),
{
    prefix(tokens,skip,cap,tokens.len());
    match d::text_prefix(tokens,skip,cap,tokens.len()) {
        Ok((p,out)) => {
            if let Ok(tail)=d::finish_model(p,(cap-out.len()) as nat) {
                assert(tail.len()==reserve(p));
                assert(body==out+tail);
            }
        },
        Err(_)=>{},
    }
}
}
