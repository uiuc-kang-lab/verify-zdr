//! Prepare the byte alphabet and adjacent merge answers once for the entire record.
use crate::tokenizer::{TokenizerError,verified_tables::MERGES};
use super::super::category_cache::fixed_piece::pick;
#[cfg(verus_keep_ghost)]
use crate::tokenizer::{verified_bpe::*,verified_core::word_value,verified_tables::BYTE_TOKENS};
use vstd::prelude::*;
#[path="bpe_tables.rs"] mod bpe_tables;
#[path="bpe_neighbors.rs"] mod bpe_neighbors;

verus! {
broadcast use vstd::seq_lib::group_seq_properties;
#[derive(Copy,Clone)]
pub(crate) struct Row { pub(crate) byte_token:u32, pub(crate) rank:u32, pub(crate) token:u32 }
pub(crate) const EMPTY:Row=Row{byte_token:0,rank:0,token:0};
pub(crate) type Rows=[Row;261];
pub(crate) type Cache=[(u32,u32);261];

#[verifier::opaque]
pub(crate) closed spec fn covers(rows:&Rows,off:int,b:Seq<u8>)->bool {
    &&& 0<=off && off+b.len()<=261
    &&& forall|i:int| 0<=i<b.len() ==> (#[trigger] rows@[off+i]).byte_token==initial(b)[i]
    &&& forall|i:int| 0<=i<b.len()-1 ==> {
        let row=#[trigger] rows@[off+i];
        (row.rank,row.token)==bpe_neighbors::answer(initial(b)[i],initial(b)[i+1])
    }
}

pub(crate) proof fn subregion(rows:&Rows,off:int,b:Seq<u8>,a:int,z:int)
    requires covers(rows,off,b),0<=a<=z<=b.len(),
    ensures covers(rows,off+a,b.subrange(a,z)),
{
    reveal(covers);
    let sub=b.subrange(a,z);
    assert forall|i:int| 0<=i<sub.len() implies (#[trigger] rows@[off+a+i]).byte_token==initial(sub)[i] by {
        assert(rows@[off+(a+i)].byte_token==initial(b)[a+i]);
        assert(sub[i]==b[a+i]);
    }
    assert forall|i:int| 0<=i<sub.len()-1 implies {
        let row=#[trigger] rows@[off+a+i];
        (row.rank,row.token)==bpe_neighbors::answer(initial(sub)[i],initial(sub)[i+1])
    } by {
        let row=rows@[off+(a+i)];
        assert((row.rank,row.token)==bpe_neighbors::answer(initial(b)[a+i],initial(b)[a+i+1]));
        assert(sub[i]==b[a+i] && sub[i+1]==b[a+i+1]);
    }
}

#[inline(never)]
pub(crate) fn prepare(raw:&[u8],rows:&mut Rows)
    requires raw.len()==261,
    ensures covers(final(rows),0,raw@),
{
    let mut i=0usize;
    while i<261
        invariant i<=261,raw.len()==261,
            forall|k:int| 0<=k<i ==> (#[trigger] rows@[k]).byte_token==initial(raw@)[k],
        decreases 261-i,
    {
        rows[i]=Row{byte_token:bpe_tables::byte_token(raw[i]),rank:0,token:0};
        i+=1;
    }
    i=0;
    while i<260
        invariant i<=260,raw.len()==261,
            forall|k:int| 0<=k<261 ==> (#[trigger] rows@[k]).byte_token==initial(raw@)[k],
            forall|k:int| 0<=k<i ==> {
                let row=#[trigger] rows@[k];
                (row.rank,row.token)==bpe_neighbors::answer(initial(raw@)[k],initial(raw@)[k+1])
            },
        decreases 260-i,
    {
        let r=rows[i];
        let (rank,token)=bpe_tables::pair(MERGES,r.byte_token,rows[i+1].byte_token,0,151387);
        rows[i]=Row{byte_token:r.byte_token,rank,token};
        i+=1;
    }
    proof {reveal(covers);}
}

#[inline(never)]
fn gather(rows:&Rows,at:usize)->(r:Row)
    requires at<261,
    ensures r==rows@[at as int],
{
    let mut r=EMPTY;
    let mut i=0usize;
    while i<261
        invariant i<=261, i>at ==> r==rows@[at as int],
        decreases 261-i,
    {
        let v=rows[i];
        r=Row{
            byte_token:pick(i==at,v.byte_token as usize,r.byte_token as usize) as u32,
            rank:pick(i==at,v.rank as usize,r.rank as usize) as u32,
            token:pick(i==at,v.token as usize,r.token as usize) as u32,
        };
        i+=1;
    }
    r
}

// Every real or padding round goes through this debit and the same kernels.
#[inline(never)]
fn step(scratch:&mut[u32],cache:&mut Cache,len:usize,left:&mut usize)->(n:usize)
    requires 1<=len<=261,len<=old(scratch).len(),*old(left)>0,
        bpe_neighbors::valid(old(cache),old(scratch)@.take(len as int)),
    ensures *final(left)+1==*old(left),final(scratch).len()==old(scratch).len(),1<=n<=len,
        bpe_neighbors::valid(final(cache),final(scratch)@.take(n as int)),
        ({let t=old(scratch)@.take(len as int);
          match best(t,(len-1) as nat) {
            None=>n==len && final(scratch)@==old(scratch)@,
            Some(m)=>n+1==len && final(scratch)@.take(n as int)==merged(t,m.at,m.token)
                && 0<=m.at && m.at+1<len,
          }}),
{
    let ghost current=scratch@.take(len as int);
    let (rank,at,token)=bpe_neighbors::choose(cache,len,Ghost(current));
    let apply=rank<u32::MAX;
    let selected=pick(apply,at,0);
    bpe_neighbors::update(cache,scratch,len,selected,token,apply);
    bpe_neighbors::compact(scratch,len,selected,token,apply);
    *left-=1;
    len-apply as usize
}

pub(super) fn bpe(bytes:&[u8],scratch:&mut[u32],output:&mut[u32],rows:&Rows,
    off:usize,cache:&mut Cache,left:&mut usize)->(result:Result<usize,TokenizerError>)
    requires covers(rows,off as int,bytes@),bytes.len()<=261,off+bytes.len()<=261,
        *old(left)+1>=bytes.len(),
    ensures final(scratch).len()==old(scratch).len(),final(output).len()==old(output).len(),
        *final(left)==if bytes.len()==0 || old(scratch).len()<bytes.len() {*old(left) as int}
                        else {*old(left)+1-bytes.len()},
        match result {
            Ok(n)=>n<=final(output).len() &&
                bpe_model(bytes@,old(scratch).len() as nat,old(output).len() as nat)==Ok(final(output)@.take(n as int)) &&
                final(output)@.skip(n as int)==old(output)@.skip(n as int),
            Err(e)=>bpe_model(bytes@,old(scratch).len() as nat,old(output).len() as nat)==Err(e) && final(output)@==old(output)@,
        },
{
    if scratch.len()<bytes.len() {return Err(TokenizerError::ScratchTooSmall);}
    let mut len=bytes.len();
    let mut i=0usize;
    while i<len
        invariant i<=len==bytes.len(),off+len<=261,len<=scratch.len(),covers(rows,off as int,bytes@),
            scratch.len()==old(scratch).len(),
            forall|k:int| 0<=k<i ==> #[trigger] scratch@[k]==initial(bytes@)[k],
            forall|k:int| 0<=k<i && k<len-1 ==> #[trigger] cache@[k]==
                bpe_neighbors::answer(initial(bytes@)[k],initial(bytes@)[k+1]),
        decreases len-i,
    {
        proof {reveal(covers);}
        let r=gather(rows,off+i);
        scratch[i]=r.byte_token;
        cache[i]=(r.rank,r.token);
        i+=1;
    }
    assert(scratch@.take(len as int) =~= initial(bytes@));
    let mut rounds=len.saturating_sub(1);
    while rounds>0
        invariant len<=bytes.len()<=261,bytes.len()<=scratch.len(),rounds<=*left,
            *left+bytes.len().saturating_sub(1)==*old(left)+rounds,
            rounds>0 ==> len>0,scratch.len()==old(scratch).len(),
            output@==old(output)@,bpe_neighbors::valid(cache,scratch@.take(len as int)),
            reduced(initial(bytes@))==reduced(scratch@.take(len as int)),
            len<=rounds+1 || best(scratch@.take(len as int),(len-1) as nat) is None,
        decreases rounds,
    {
        let ghost t=scratch@.take(len as int);
        len=step(scratch,cache,len,left);
        proof {reveal(reduced);}
        rounds-=1;
    }
    proof {reveal(reduced);}
    assert(scratch@.take(len as int)==reduced(initial(bytes@)));
    bpe_neighbors::write_result(scratch,len,output);
    if output.len()<len {Err(TokenizerError::OutputTooSmall)} else {Ok(len)}
}

#[inline(never)]
pub(crate) fn finish(scratch:&mut[u32],cache:&mut Cache,left:&mut usize)
    requires old(scratch).len()>0,
    ensures *final(left)==0,final(scratch)@==old(scratch)@,
{
    while *left>0
        invariant scratch.len()>0,scratch@==old(scratch)@,
        decreases *left,
    {
        proof {reveal(best);}
        let _=step(scratch,cache,1,left);
    }
}

pub(crate) fn clear(rows:&mut Rows,cache:&mut Cache)
    ensures forall|i:int| 0<=i<261 ==> #[trigger] final(rows)@[i]==EMPTY,
        forall|i:int| 0<=i<261 ==> #[trigger] final(cache)@[i]==(0u32,0u32),
{
    bpe_neighbors::clear(cache);
    let mut i=0usize;
    while i<261 invariant i<=261,forall|j:int| 0<=j<i ==> #[trigger] rows@[j]==EMPTY, decreases 261-i,
    {rows[i]=EMPTY;i+=1;}
    core::hint::black_box(&*rows);
}
}
