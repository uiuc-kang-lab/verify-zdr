//! The proof-side projection of the qualified normal native rendering cuts.
use crate::{decision::{self,Release,amount,admitted},text_decode_folds as folds};
use crate::tokenizer::{verified_decode as d,verified_tables::{special,token_model}};
use vstd::prelude::*;

verus! {

/// The append kernel copies each emitted byte with a separate byte-width store.
pub open spec fn ones(n:nat)->Seq<u8> {Seq::new(n,|_:int|1u8)}
proof fn ones_total(n:nat)
    ensures amount(ones(n))==n, admitted(ones(n)),
    decreases n,
{
    if n>0 {assert(ones(n).drop_last() =~= ones((n-1) as nat));ones_total((n-1) as nat);}
}

/// Only writes that append to the decoder's output are projected here. The
/// private token bytes and pending decoder state are proof witnesses.
pub open spec fn byte_rows(p:Seq<u8>,token:Seq<u8>,cap:nat,n:nat)->Seq<u8>
    decreases n,
{
    if n==0 {Seq::empty()} else {
        let i=(n-1) as nat;
        let before=byte_rows(p,token,cap,i);
        match d::feed_prefix(p,token,cap,i) {
            Ok((pending,_)) => before + ones(d::byte_step(pending,token[i as int]).1.len()),
            Err(_) => before,
        }
    }
}

proof fn byte_sum(p:Seq<u8>,token:Seq<u8>,cap:nat,n:nat)
    requires n<=token.len(),
    ensures match d::feed_prefix(p,token,cap,n) {
        Ok((_,out)) => amount(byte_rows(p,token,cap,n))==out.len() && admitted(byte_rows(p,token,cap,n)),
        Err(_) => true,
    },
    decreases n,
{
    reveal(d::feed_prefix);
    if n>0 {
        let i=(n-1) as nat;
        byte_sum(p,token,cap,i);
        if let Ok((pending,_))=d::feed_prefix(p,token,cap,i) {
            let count=d::byte_step(pending,token[i as int]).1.len();
            ones_total(count);
            decision::join(byte_rows(p,token,cap,i),ones(count));
        }
    }
}

pub open spec fn token_rows(state:folds::Prefix,id:u32,cap:nat)->Seq<u8>{
    match state {
        Ok((p,out)) => if special(id){Seq::empty()} else {
            match token_model(id) {
                Ok(token)=>byte_rows(p,token,(cap-out.len()) as nat,token.len()),
                Err(_)=>Seq::empty(),
            }
        },
        Err(_)=>Seq::empty(),
    }
}

pub open spec fn rows(ids:Seq<u32>,states:Seq<folds::Prefix>,cap:nat,n:nat)->Seq<u8>
    decreases n,
{
    if n==0 {Seq::empty()} else {
        let i=(n-1) as nat;
        rows(ids,states,cap,i)+token_rows(states[i as int],ids[i as int],cap)
    }
}

proof fn tokens_sum(ids:Seq<u32>,states:Seq<folds::Prefix>,cap:nat,n:nat)
    requires n<=ids.len(), states.len()==ids.len()+1, states[0]==Ok((Seq::empty(),Seq::empty())),
        forall|i:int|0<=i<n ==> #[trigger] states[i+1]==folds::next_token(states[i],ids[i],cap),
    ensures match states[n as int] {
        Ok((_,out)) => amount(rows(ids,states,cap,n))==out.len() && admitted(rows(ids,states,cap,n)),
        Err(_) => true,
    },
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        tokens_sum(ids,states,cap,i);
        assert(states[i as int+1]==folds::next_token(states[i as int],ids[i as int],cap));
        if let Ok((p,out))=states[i as int] {
            let id=ids[i as int];
            if !special(id) {
                if let Ok(token)=token_model(id) {
                    byte_sum(p,token,(cap-out.len()) as nat,token.len());
                }
            }
            decision::join(rows(ids,states,cap,i),token_rows(states[i as int],id,cap));
        }
    }
}

/// The successful replacement finish uses a halfword and then a byte. Suffix
/// clearing, state/result stores, temporary writes and subsequent sealing are outside this projection.
pub open spec fn successful_rows(ids:Seq<u32>,states:Seq<folds::Prefix>,cap:nat)->Seq<u8>{
    let earlier=rows(ids,states,cap,ids.len());
    match states.last() {
        Ok((p,_)) if p.len()>0 => earlier+seq![2u8,1u8],
        _ => earlier,
    }
}

pub proof fn licensed(r:Release,socket:usize,invocation:u64,cap:u32,
    generated:Seq<u32>,accepted:nat,storage:nat,states:Seq<folds::Prefix>,body:Seq<u8>)
    requires accepted<=generated.len(),states.len()==accepted+1,
        states[0]==Ok((Seq::empty(),Seq::empty())),
        forall|i:int|0<=i<accepted ==> #[trigger] states[i+1]==folds::next_token(states[i],generated[i],if storage<cap {storage}else{cap as nat}),
        folds::finish_record(states.last(),if storage<cap {storage}else{cap as nat})==Ok(body),
        r matches Release::Complete{socket:s,invocation:id,widths:w} && s==socket && id==invocation
            && w@==successful_rows(generated.take(accepted as int),states,if storage<cap {storage}else{cap as nat}),
    ensures decision::rule(r,invocation,cap,socket)==Some(body.len() as u32),
        body.len()<=cap, d::decode_model(generated.take(accepted as int),true,if storage<cap {storage}else{cap as nat})==Ok(body),
{
    let limit=if storage<cap {storage}else{cap as nat};
    let ids=generated.take(accepted as int);
    assert forall|i:int|0<=i<accepted implies #[trigger] states[i+1]==folds::next_token(states[i],ids[i],limit) by {}
    folds::accepted_text(generated,accepted,cap as nat,storage,states);
    folds::token_trace(ids,limit,states,accepted);
    tokens_sum(ids,states,limit,accepted);
    if let Ok((pending,_))=states.last() {
        if pending.len()>0 {
            let tail=seq![2u8,1u8];
            assert(admitted(tail) && amount(tail)==3) by {
                assert forall|j:int| 0<=j<tail.len() implies #[trigger] tail[j]==1u8 || tail[j]==2u8 by {
                    if j==0 {} else {assert(j==1);}
                }
                reveal_with_fuel(amount,3);
                assert(tail.drop_last() =~= seq![2u8]);
                assert(tail.drop_last().drop_last() =~= Seq::<u8>::empty());
            }
            decision::join(rows(ids,states,limit,accepted),tail);
        }
    }
}
}
