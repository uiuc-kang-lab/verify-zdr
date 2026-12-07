//! Connect the cached-class insertion position to the tokenizer model.
mod fixed_order;
use confined_inference::tokenizer::verified_normalization::{insertion_at, combining_value};
use vstd::prelude::*;

verus! {
proof fn same_position(rows:Seq<u64>, chars:Seq<u32>, n:nat, cp:u32)
    requires n<=rows.len(), n<=chars.len(),
        forall|i:int| 0<=i<n ==> (#[trigger] rows[i] >> 32)==combining_value(chars[i]) as u64,
    ensures fixed_order::position(rows,n,combining_value(cp))==insertion_at(chars,cp,n as int),
    decreases n,
{
    reveal(insertion_at);
    if n>0 {
        assert((rows[n-1] >> 32)==combining_value(chars[n-1]) as u64);
        same_position(rows,chars,(n-1) as nat,cp);
    }
}
}

verus! {
spec fn represents(rows:Seq<u64>, chars:Seq<u32>) -> bool {
    chars.len()<=rows.len() && forall|j:int| 0<=j<chars.len() ==>
        (#[trigger] rows[j] as u32)==chars[j] && rows[j] >> 32 == combining_value(chars[j]) as u64
}

fn ordered_step(rows:&mut [u64;165],used:usize,cp:u32,cc:u32,active:bool,Ghost(chars):Ghost<Seq<u32>>) -> (next:usize)
    requires represents(old(rows)@,chars), used==chars.len(), active ==> used<165, cc==combining_value(cp),
    ensures next==used+if active {1int} else {0int}, represents(final(rows)@, if active {
        confined_inference::tokenizer::verified_normalization::insert_value(chars,cp)
    } else { chars }),
{
    let ghost before=rows@;
    let value=fixed_order::record(cp,cc);
    proof { same_position(before,chars,used as nat,cp); }
    let (next, overflow)=fixed_order::part(rows,used,cp,cc,active);
    assert(!overflow);
    if active {
        let ghost at=insertion_at(chars,cp,used as int);
        let ghost result=chars.take(at)+seq![cp]+chars.skip(at);
        assert forall|j:int| 0<=j<result.len() implies
            (#[trigger] rows@[j] as u32)==result[j] && rows@[j] >> 32 == combining_value(result[j]) as u64 by {
            if j<at {assert(result[j]==chars[j]);}
            else if j==at {assert(result[j]==cp);}
            else {assert(result[j]==chars[j-1]);}
        }
    }
    next
}
}

verus! {
spec fn ordered_prefix(stream:Seq<(u32,u32,bool)>, n:nat) -> Seq<u32>
    recommends n<=stream.len()
    decreases n,
{
    if n==0 { Seq::empty() }
    else {
        let (cp,_,present)=stream[n-1];
        let prior=ordered_prefix(stream,(n-1) as nat);
        if present { confined_inference::tokenizer::verified_normalization::insert_value(prior,cp) }
        else { prior }
    }
}

// Stable insertion adds one element for a present candidate. Inactive
// candidates preserve the sequence, including when all 165 slots are full.
proof fn prefix_room(stream:Seq<(u32,u32,bool)>,i:nat,end:nat)
    requires i<end<=stream.len(),stream[i as int].2,
    ensures ordered_prefix(stream,i).len()<ordered_prefix(stream,end).len(),
    decreases end-i,
{
    let last=end as int-1;
    let prior=ordered_prefix(stream,last as nat);
    let (cp,_,active)=stream[last];
    if active { insertion_bounds(prior,cp,prior.len()); }
    if i<last { prefix_room(stream,i,last as nat); }
}

// Flatten the four candidates per template byte in the same order as the driver.
fn fold_candidates(rows:&mut [u64;165],stream:&[(u32,u32,bool);532]) -> (used:usize)
    requires forall|i:int| 0<=i<532 ==> (#[trigger] stream@[i]).1==combining_value(stream@[i].0),
        ordered_prefix(stream@,532).len()<=165,
    ensures used==ordered_prefix(stream@,532).len(), represents(final(rows)@,ordered_prefix(stream@,532)),
{
    let mut i=0usize;
    let mut used=0usize;
    while i<532
        invariant i<=532, used==ordered_prefix(stream@,i as nat).len(),
            forall|j:int| 0<=j<532 ==> (#[trigger] stream@[j]).1==combining_value(stream@[j].0),
            ordered_prefix(stream@,532).len()<=165,
            represents(rows@,ordered_prefix(stream@,i as nat)),
        decreases 532-i,
    {
        let (cp,cc,active)=stream[i];
        let ghost prior=ordered_prefix(stream@,i as nat);
        proof { if active { prefix_room(stream@,i as nat,532); } }
        used=ordered_step(rows,used,cp,cc,active,Ghost(prior));
        if active {
            let ghost at=insertion_at(prior,cp,prior.len() as int);
            assert(0<=at<=prior.len()) by { insertion_bounds(prior,cp,prior.len()); }
        }
        i+=1;
    }
    used
}

proof fn insertion_bounds(chars:Seq<u32>,cp:u32,n:nat)
    requires n<=chars.len(),
    ensures 0<=insertion_at(chars,cp,n as int)<=n,
    decreases n,
{
    reveal(insertion_at);
    if n>0 { insertion_bounds(chars,cp,(n-1) as nat); }
}
}

#[path="prompt_admission.rs"]
mod admission;
use confined_inference::tokenizer::{self,verified_normalization as norm};
use vstd::utf8;

verus! {
// Each physical byte contributes four candidates. Continuations and padding
// consume a group without consuming a scalar from the logical input.
spec fn group(stream:Seq<(u32,u32,bool)>,start:int,parts:Seq<u32>)->bool {
    parts.len()<=4 && forall|k:int| 0<=k<4 ==>
        (#[trigger] stream[start+k]).2==(k<parts.len()) &&
        (k<parts.len() ==> stream[start+k].0==parts[k])
}

spec fn packed(stream:Seq<(u32,u32,bool)>,slot:nat,text:Seq<char>)->bool
    decreases 133-slot,
{
    if slot>=133 { text.len()==0 }
    else if stream[4*slot as int].2 {
        text.len()>0 && (norm::decomposition_value(text[0] as u32) matches Ok(parts) &&
            group(stream,4*slot as int,parts) && packed(stream,slot+1,text.drop_first()))
    } else { group(stream,4*slot as int,Seq::empty()) && packed(stream,slot+1,text) }
}

proof fn insert_group(stream:Seq<(u32,u32,bool)>,start:nat,parts:Seq<u32>,k:nat)
    requires start+4<=stream.len(), k<=4,group(stream,start as int,parts),
    ensures ordered_prefix(stream,start+k)==norm::insert_many(ordered_prefix(stream,start),parts,
        if k<parts.len() {k} else {parts.len()}),
    decreases k,
{
    reveal(norm::insert_many);
    if k>0 {
        let i=k as int-1;
        insert_group(stream,start,parts,i as nat);
        assert(stream[start+i].2==(i<parts.len()));
    }
}

proof fn fold_model(stream:Seq<(u32,u32,bool)>,slot:nat,text:Seq<char>)
    requires stream.len()==532,slot<=133,packed(stream,slot,text),
        norm::decompose_from(text,ordered_prefix(stream,4*slot),165).is_ok(),
    ensures norm::decompose_from(text,ordered_prefix(stream,4*slot),165)
        ==Ok(ordered_prefix(stream,532)),
    decreases 133-slot,
{
    reveal(norm::decompose_from);
    if slot<133 {
        if stream[4*slot as int].2 {
            let parts=norm::decomposition_value(text[0] as u32).unwrap();
            insert_group(stream,4*slot,parts,4);
            fold_model(stream,slot+1,text.drop_first());
        } else {
            insert_group(stream,4*slot,Seq::empty(),4);
            reveal(norm::insert_many);
            fold_model(stream,slot+1,text);
        }
    }
}

fn fold_formatted(rows:&mut [u64;165],stream:&[(u32,u32,bool);532],Ghost(user):Ghost<Seq<u8>>)
    -> (used:usize)
    requires admission::ascii_template(),admission::decomposition_rows(),
        utf8::valid_utf8(user),user.len()<=64,
        packed(stream@,0,utf8::decode_utf8(tokenizer::format_bytes(None,user))),
        forall|i:int| 0<=i<532 ==> (#[trigger] stream@[i]).1==combining_value(stream@[i].0),
    ensures used<=165,
        norm::decompose_from(utf8::decode_utf8(tokenizer::format_bytes(None,user)),Seq::empty(),165)
            matches Ok(parts) && used==parts.len() && represents(final(rows)@,parts),
{
    proof {
        admission::bounded_ordering(user,165);
        fold_model(stream@,0,utf8::decode_utf8(tokenizer::format_bytes(None,user)));
    }
    fold_candidates(rows,stream)
}
}
