// Cut-to-source induction for the native per-byte append and the outer token loop.
use crate::tokenizer::{TokenizerError, verified_core::word_value, verified_decode as d,
    verified_tables::{BYTES, OFFSETS, special, token_model}};
use vstd::prelude::*;

verus! {

pub type Prefix = Result<(Seq<u8>,Seq<u8>),TokenizerError>;

pub open spec fn next_byte(state: Prefix, byte: u8, cap: nat) -> Prefix {
    match state {
        Err(e) => Err(e),
        Ok((p,out)) => {
            let step = d::byte_step(p,byte);
            if out.len() + step.1.len() > cap { Err(TokenizerError::OutputTooSmall) }
            else { Ok((step.0, out + step.1)) }
        },
    }
}

// The byte-state kernel supplies byte_step; the native append and error paths
// determine the remaining fields. Once execution fails, its result is retained.
pub proof fn byte_trace(bytes: Seq<u8>, p: Seq<u8>, cap: nat, states: Seq<Prefix>, n: nat)
    requires n <= bytes.len(), states.len() == bytes.len()+1,
        states[0] == Ok((p,Seq::<u8>::empty())),
        forall|i:int| 0 <= i < n ==> #[trigger] states[i+1] == next_byte(states[i],bytes[i],cap),
    ensures states[n as int] == d::feed_prefix(p,bytes,cap,n),
    decreases n,
{
    reveal(d::feed_prefix);
    if n > 0 {
        let i = n as int - 1;
        byte_trace(bytes,p,cap,states,i as nat);
        assert(states[i+1] == next_byte(states[i],bytes[i],cap));
        match states[i] { Ok((_,_))=>{}, Err(_)=>{} }
    }
}

// The two loads in the linked lookup are little-endian words from OFFSETS.
pub proof fn lookup(id: u32, lo: u32, hi: u32)
    requires id < 151669 ==> lo == word_value(OFFSETS@,id as int)
                && hi == word_value(OFFSETS@,id as int + 1)
                && lo < hi && hi <= BYTES@.len(),
    ensures special(id) == (151643 <= id < 151657),
        id >= 151669 ==> token_model(id) == Err(TokenizerError::InvalidToken),
        id < 151669 ==> token_model(id) == Ok(BYTES@.subrange(lo as int,hi as int)),
{}

pub proof fn ordinary_token(p: Seq<u8>, id: u32, bytes: Seq<u8>, cap: nat, states: Seq<Prefix>)
    requires !special(id),
        token_model(id) == Ok(bytes),
        states.len() == bytes.len()+1, states[0] == Ok((p,Seq::<u8>::empty())),
        forall|i:int| 0 <= i < bytes.len() ==> #[trigger] states[i+1] == next_byte(states[i],bytes[i],cap),
    ensures states.last() == d::push_model(p,id,true,cap),
{
    byte_trace(bytes,p,cap,states,bytes.len());
}

pub open spec fn next_token(state: Prefix, id: u32, cap: nat) -> Prefix {
    match state {
        Err(e) => Err(e),
        Ok((p,out)) => match d::push_model(p,id,true,(cap-out.len()) as nat) {
            Err(e) => Err(e),
            Ok((q,bytes)) => Ok((q,out+bytes)),
        },
    }
}

pub proof fn push_bound(p: Seq<u8>, id: u32, cap: nat)
    ensures match d::push_model(p,id,true,cap) {
        Ok((_,bytes)) => bytes.len() <= cap,
        Err(_) => true,
    },
{
    if !special(id) {
        match token_model(id) {
            Ok(bytes) => { reveal(d::feed_prefix); },
            Err(_) => {},
        }
    }
}

pub proof fn token_trace(tokens: Seq<u32>, cap: nat, states: Seq<Prefix>, n: nat)
    requires n <= tokens.len(), states.len() == tokens.len()+1,
        states[0] == Ok((Seq::<u8>::empty(),Seq::<u8>::empty())),
        forall|i:int| 0 <= i < n ==> #[trigger] states[i+1] == next_token(states[i],tokens[i],cap),
    ensures states[n as int] == d::text_prefix(tokens,true,cap,n),
        match states[n as int] { Ok((_,out)) => out.len() <= cap, Err(_) => true },
    decreases n,
{
    reveal(d::text_prefix);
    if n > 0 {
        let i = n as int - 1;
        token_trace(tokens,cap,states,i as nat);
        assert(states[i+1] == next_token(states[i],tokens[i],cap));
        match states[i] {
            Ok((p,out)) => { push_bound(p,tokens[i],(cap-out.len()) as nat); },
            Err(_) => {},
        }
    }
}

pub open spec fn finish_record(last: Prefix, capacity: nat) -> Result<Seq<u8>,TokenizerError> {
    match last {
        Err(e) => Err(e),
        Ok((p,bytes)) => {
            if p.len() == 0 { Ok(bytes) }
            else if bytes.len() + 3 <= capacity { Ok(bytes + seq![0xefu8,0xbfu8,0xbdu8]) }
            else { Err(TokenizerError::OutputTooSmall) }
        },
    }
}

pub proof fn accepted_text(generated: Seq<u32>, accepted: nat, policy: nat, storage: nat, states: Seq<Prefix>)
    requires accepted <= generated.len(), states.len() == accepted+1,
        states[0] == Ok((Seq::<u8>::empty(),Seq::<u8>::empty())),
        forall|i:int| 0 <= i < accepted ==> #[trigger] states[i+1] == next_token(states[i],generated[i],if policy<storage {policy}else{storage}),
    ensures finish_record(states.last(),if policy<storage {policy}else{storage}) ==
        d::decode_model(generated.take(accepted as int),true,if policy<storage {policy}else{storage}),
{
    let cap=if policy<storage {policy}else{storage};
    let input=generated.take(accepted as int);
    assert forall|i:int| 0 <= i < accepted implies #[trigger] states[i+1] == next_token(states[i],input[i],cap) by {};
    token_trace(input,cap,states,accepted);
    assert(states.last() == d::text_prefix(input,true,cap,input.len()));
    match states.last() {
        Ok((p,out)) => {
            assert(d::text_prefix(input,true,cap,input.len()) == Ok((p,out)));
            let left = (cap-out.len()) as nat;
            if p.len()==0 {
                assert(d::finish_model(p,left) == Ok(Seq::<u8>::empty()));
                assert(out+Seq::<u8>::empty() =~= out);
                assert(d::decode_model(input,true,cap) == Ok(out));
            } else if out.len()+3<=cap {
                assert(left>=3);
                assert(d::replacement() =~= seq![0xefu8,0xbfu8,0xbdu8]);
                assert(d::finish_model(p,left) == Ok(d::replacement()));
                assert(d::decode_model(input,true,cap) == Ok(out+d::replacement()));
            } else {
                assert(left<3);
                assert(d::finish_model(p,left) == Err(TokenizerError::OutputTooSmall));
                assert(d::decode_model(input,true,cap) == Err(TokenizerError::OutputTooSmall));
            }
        }
        Err(e) => { assert(d::decode_model(input,true,cap) == Err(e)); },
    }
}
} // verus!
