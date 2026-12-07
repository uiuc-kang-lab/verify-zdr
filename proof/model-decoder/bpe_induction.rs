// Source certificates for the native search, per-round value and copy invariants.
use crate::tokenizer::{TokenizerError, verified_bpe as b, verified_core as c, verified_tables as t};
use vstd::prelude::*;

verus! {
pub proof fn binary_search_step(left:u32,right:u32,low:int,high:int)
    requires 0<=low<high<=t::MERGES@.len()/16,
    ensures ({
        let mid=low+(high-low)/2;
        let a=c::word_value(t::MERGES@,4*mid);
        let d=c::word_value(t::MERGES@,4*mid+1);
        c::pair_search(t::MERGES@,4,left,right,low,high) ==
            if a<left || (a==left && d<right) {c::pair_search(t::MERGES@,4,left,right,mid+1,high)}
            else if a>left || (a==left && d>right) {c::pair_search(t::MERGES@,4,left,right,low,mid)}
            else {Some(4*mid)}
    }),
{reveal(c::pair_search);}

pub proof fn empty_search(left:u32,right:u32,k:int)
    ensures c::pair_search(t::MERGES@,4,left,right,k,k)==None,
{reveal(c::pair_search);}

pub proof fn initial_bytes(data:Seq<u8>,scratch:Seq<u32>)
    requires data.len()<=scratch.len(),forall|i:int| 0<=i<data.len()
        ==> #[trigger] scratch[i]==c::word_value(t::BYTE_TOKENS@,data[i] as int),
    ensures scratch.take(data.len() as int)==b::initial(data),
{assert(scratch.take(data.len() as int) =~= b::initial(data));}

pub open spec fn select_rank(prior:Option<b::Merge>,at:int,record:Option<int>)->Option<b::Merge>{
    match record {
        None=>prior,
        Some(i)=>{
            let rank=c::word_value(t::MERGES@,i+2);
            let old=match prior {None=>u32::MAX,Some(m)=>m.rank};
            if rank<old {Some(b::Merge{rank, at, token:c::word_value(t::MERGES@,i+3)})}
            else {prior}
        },
    }
}
pub proof fn scan_step(tokens:Seq<u32>,j:nat)
    requires j+1<tokens.len(),
    ensures b::best(tokens,j+1)==select_rank(b::best(tokens,j),j as int,
        c::pair_search(t::MERGES@,4,tokens[j as int],tokens[j as int+1],0,t::MERGES@.len() as int/16)),
{reveal(b::best);}

pub proof fn best_bounds(tokens:Seq<u32>,count:nat)
    requires count<tokens.len(),
    ensures match b::best(tokens,count) {
        Some(m)=>0<=m.at<count && m.rank<u32::MAX, None=>true,
    },
    decreases count,
{
    if count==0 { reveal(b::best); }
    else {
        let j=(count-1) as nat;
        best_bounds(tokens,j);
        scan_step(tokens,j);
        match b::best(tokens,j) { None=>{},Some(_)=>{} }
    }
}

pub open spec fn shift_prefix(words:Seq<u32>,current:Seq<u32>,at:int,token:u32,j:int)->bool{
    &&& words.len()==current.len() && 0<=at<j<words.len()
    &&& forall|k:int| 0<=k<words.len() ==> #[trigger] current[k]==
        if k<at {words[k]} else if k==at {token} else if k<j {words[k+1]} else {words[k]}
}

// The two overlapping 128-bit loads precede both stores, so the eight
// right-hand words all come from the same pre-copy image. The scalar cut
// establishes the identical relation for count one.
pub proof fn inserted(words:Seq<u32>,after:Seq<u32>,at:int,token:u32)
    requires 0<=at && at+2<=words.len(),after==words.update(at,token),
    ensures shift_prefix(words,after,at,token,at+1),
{}

pub proof fn shift_chunk(words:Seq<u32>,prior:Seq<u32>,next:Seq<u32>,at:int,token:u32,j:int,count:int)
    requires shift_prefix(words,prior,at,token,j), 0<count, j+count<words.len(),
        next.len()==prior.len(),forall|k:int| 0<=k<next.len() ==> #[trigger] next[k] ==
            if j<=k<j+count {prior[k+1]} else {prior[k]},
    ensures shift_prefix(words,next,at,token,j+count),
{
    assert forall|k:int| 0<=k<words.len() implies #[trigger] next[k]==
        if k<at {words[k]} else if k==at {token} else if k<j+count {words[k+1]} else {words[k]} by {
        if j<=k<j+count {assert(prior[k+1]==words[k+1]);}
    }
}
pub proof fn shifted(words:Seq<u32>,done:Seq<u32>,at:int,token:u32)
    requires 0<=at && at+2<=words.len(),shift_prefix(words,done,at,token,words.len() as int-1),
    ensures done.take(words.len() as int-1)==b::merged(words,at,token),
{
    assert(done.take(words.len() as int-1) =~= b::merged(words,at,token));
}

pub proof fn reduce_one(words:Seq<u32>,at:int,token:u32,rank:u32)
    requires words.len()>1,0<=at && at+2<=words.len(),
        b::best(words,(words.len()-1) as nat)==Some(b::Merge{rank,at,token}),
    ensures b::reduced(words)==b::reduced(b::merged(words,at,token)),
        b::merged(words,at,token).len()+1==words.len(),
{reveal(b::reduced);}

pub proof fn stable(words:Seq<u32>)
    requires words.len()<=1 || b::best(words,(words.len()-1) as nat)==None,
    ensures b::reduced(words)==words,
{reveal(b::reduced);}

pub proof fn publish(data:Seq<u8>,scratch_cap:nat,out_cap:nat,words:Seq<u32>,result:Seq<u32>)
    requires data.len()<=scratch_cap,
        words==b::reduced(b::initial(data)),
        words.len()<=out_cap ==> result.take(words.len() as int)==words,
    ensures b::bpe_model(data,scratch_cap,out_cap)==
        if out_cap<words.len(){Err(TokenizerError::OutputTooSmall)}else{Ok(result.take(words.len() as int))},
{}

// Every successful round has one fewer live word. Repeated applications
// carry the original model value to a stable final prefix.
pub open spec fn legal_rounds(path:Seq<Seq<u32>>,moves:Seq<b::Merge>)->bool {
    &&& path.len()==moves.len()+1
    &&& forall|i:int| 0<=i<moves.len() ==> {
        let words=path[i]; let m=#[trigger] moves[i];
        &&& words.len()>1
        &&& b::best(words,(words.len()-1) as nat)==Some(m)
        &&& 0<=m.at && m.at+2<=words.len()
        &&& path[i+1]==b::merged(words,m.at,m.token)
    }
}
pub proof fn reduced_path(path:Seq<Seq<u32>>,moves:Seq<b::Merge>,n:nat)
    requires legal_rounds(path,moves),n<=moves.len(),
    ensures b::reduced(path[0])==b::reduced(path[n as int]),
    decreases n,
{
    if n>0 {
        let i=n as int-1;
        reduced_path(path,moves,i as nat);
        let m=moves[i];
        reduce_one(path[i],m.at,m.token,m.rank);
    }
}
pub proof fn bounded_completion(data:Seq<u8>,sc:nat,oc:nat,path:Seq<Seq<u32>>,moves:Seq<b::Merge>)
    requires sc>=data.len(),legal_rounds(path,moves),path[0]==b::initial(data),
        path.last().len()<=1 || b::best(path.last(),(path.last().len()-1) as nat)==None,
    ensures b::bpe_model(data,sc,oc)==if path.last().len()>oc {
        Err(TokenizerError::OutputTooSmall)
    } else { Ok(path.last()) },
{
    reduced_path(path,moves,moves.len());
    stable(path.last());
    assert(path.last()==path[moves.len() as int]);
}
pub proof fn copy_chunk(current:Seq<u32>,after:Seq<u32>,original:Seq<u32>,tokens:Seq<u32>,j:int,k:int)
    requires 0<=j<j+k<=tokens.len()<=original.len(),
        current.len()==original.len(),after.len()==original.len(),
        forall|i:int| 0<=i<current.len() ==> #[trigger] current[i]==if i<j {tokens[i]}else{original[i]},
        forall|i:int| 0<=i<after.len() ==> #[trigger] after[i]==if j<=i<j+k {tokens[i]}else{current[i]},
    ensures forall|i:int| 0<=i<after.len() ==> #[trigger] after[i]==if i<j+k {tokens[i]}else{original[i]},
{}

pub proof fn short_scratch(data:Seq<u8>,scratch_cap:nat,out_cap:nat)
    requires scratch_cap<data.len(),
    ensures b::bpe_model(data,scratch_cap,out_cap)==Err(TokenizerError::ScratchTooSmall),
{}
}
