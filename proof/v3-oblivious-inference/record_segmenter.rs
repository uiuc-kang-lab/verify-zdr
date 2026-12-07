//! Form group-labelled input for the record-wide BPE reducer.
use super::{bounded_bpe::bpe_tables,segment_schedule};
use super::super::category_cache::fixed_piece::{Full,charged_length,pick};
use super::record_piece_merges::*;
use crate::tokenizer::verified_tables::BYTE_TOKENS;
#[cfg(verus_keep_ghost)]
use crate::tokenizer::{verified_core::word_value,verified_bpe::initial,verified_encode::{boundary_subsequence,encode_tokens}};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::*;

verus! {
pub(super) const EMPTY:Slot=Slot{group:261,token:0};

#[inline(never)]
fn store(raw:&[u8],source:usize,id:u32,literal:bool,out:&mut [Slot;262],at:usize,group:u32,credit:&mut usize)
    requires raw.len()==261,*old(credit)>0,
    ensures *final(credit)+1==*old(credit),
        forall|j:int| 0<=j<262 ==> word(#[trigger] final(out)@[j])==
            if j==at && j<261 {(group as int,if literal {id} else {
                word_value(BYTE_TOKENS@,if source<261 {raw@[source as int] as int} else {0int})})}
            else {word(old(out)@[j])},
{
    let mut byte=0u8;
    let mut i=0usize;
    while i<261
        invariant raw.len()==261,i<=261,byte==if source<i {raw@[source as int]} else {0u8},
        decreases 261-i,
    {
        byte=pick(i==source,raw[i] as usize,byte as usize) as u8; i+=1;
    }
    let token=bpe_tables::byte_token(byte);
    let value=pick(literal,id as usize,token as usize) as u32;
    i=0;
    while i<261
        invariant i<=261,forall|j:int| 0<=j<262 ==> word(#[trigger] out@[j])==
            if j==at && j<i {(group as int,value)} else {word(old(out)@[j])},
        decreases 261-i,
    {
        let old=out[i];let write=i==at;
        out[i]=Slot{group:pick(write,group as usize,old.group as usize) as u32,
                    token:pick(write,value as usize,old.token as usize) as u32};
        i+=1;
    }
    *credit-=1;
}

proof fn packed_append(p:Pieces,t:Seq<u32>,g:int)
    ensures packed(p.push(t),g)==packed(p,g)+labelled(t,g+p.len()),
        tokens(p.push(t))==tokens(p)+t.len(),
    decreases p.len(),
{
    if p.len()==0 {
        reveal_with_fuel(packed,2);reveal_with_fuel(tokens,2);
        assert(p.push(t)[0]==t);
        assert(p.push(t).drop_first() =~= Seq::<Seq<u32>>::empty());
    } else {
        packed_append(p.drop_first(),t,g+1);
        assert(p.push(t).drop_first() =~= p.drop_first().push(t));
        assert(p.push(t)[0]==p[0]);
        assert(packed(p.push(t),g) =~= packed(p,g)+labelled(t,g+p.len()));
    }
}

pub open spec fn part(raw:Seq<u8>,start:usize,n:usize,id:u32,literal:bool)->Seq<u32> {
    if literal {seq![id]} else {initial(raw.subrange(start as int,start+n))}
}

fn append(raw:&[u8],start:usize,n:usize,id:u32,literal:bool,out:&mut [Slot;262],
    used:usize,group:usize,credit:&mut usize,Ghost(p):Ghost<Pieces>)
    requires raw.len()==261,start+n<=261,0<n,group==p.len()<261,used==tokens(p),
        used+n<=261,*old(credit)>=n,represents(old(out),p),
    ensures ({
        let t=part(raw@,start,n,id,literal);
        &&& represents(final(out),p.push(t))
        &&& *final(credit)+t.len()==*old(credit)
    }),
{
    let count=if literal {1} else {n};
    let ghost t=part(raw@,start,n,id,literal);
    let mut i=0usize;
    proof {packed_append(p,t,0);widths(p,0);}
    while i<count
        invariant t==part(raw@,start,n,id,literal), count==t.len(),i<=count<=n,start+n<=261,used+n<=261,raw.len()==261,
            *credit+i==*old(credit),*old(credit)>=n,group==p.len()<261,used==tokens(p),
            represents(old(out),p),word(out@[261])==word(old(out)@[261]),
            forall|j:int| 0<=j<261 ==> word(#[trigger] out@[j])==
                if used<=j<used+i {(group as int,t[j-used])} else {word(old(out)@[j])},
        decreases count-i,
    {
        proof {
            if literal {assert(i==0);assert(t[i as int]==id);}
            else {
                assert(raw@.subrange(start as int,start+n)[i as int]==raw@[start+i]);
                assert(t[i as int]==word_value(BYTE_TOKENS@,raw@[start+i] as int));
            }
        }
        store(raw,start+i,id,literal,out,used+i,group as u32,credit);
        assert(word(out@[used+i])==(group as int,t[i as int]));
        i+=1;
    }
    assert forall|j:int| 0<=j<261 implies word(#[trigger] out@[j])==storage(p.push(t))[j] by {
        if used<=j<used+count {
            assert(packed(p.push(t),0)[j]==labelled(t,group as int)[j-used]);
        }
    }
}
}

verus! {
proof fn join_one(p:Pieces,t:Seq<u32>,tail:Option<Pieces>)
    ensures join_parts(p.push(t),tail)==join_parts(p,join_parts(seq![t],tail)),
{
    if let Some(x)=tail {assert(p.push(t)+x =~= p+(seq![t]+x));}
}

#[verifier::rlimit(80)]
fn pack_plain(raw:&[u8],off:usize,view:Full,out:&mut [Slot;262],
    used:usize,group:usize,writes:&mut usize,scans:&mut usize,Ghost(p):Ghost<Pieces>)
    ->(result:(usize,usize))
    requires raw.len()==261,off+view.len()<=261,view.spec_bytes()==raw@.subrange(off as int,off+view.len()),
        used==tokens(p),p.len()==group<=used,used<=off,represents(old(out),p),
        view.len()<=*old(writes),view.len()<=*old(scans),
    ensures plain_parts(view.spec_bytes()).is_some(),({
        let done=p+plain_parts(view.spec_bytes()).unwrap();
        &&& represents(final(out),done)
        &&& result.0==used+view.len() && result.0==tokens(done) && result.1==done.len()<=result.0
        &&& *final(writes)+view.len()==*old(writes)
        &&& *final(scans)<=*old(scans)<=*final(scans)+view.len()
    }),
{
    let bytes=view.as_bytes();
    let mut i=0usize; let mut g=group;
    let ghost mut done=p;
    proof {is_char_boundary_start_end_of_seq(view.spec_bytes());assert(bytes@.skip(0) =~= bytes@);}
    while i<view.len()
        invariant raw.len()==261,off+view.len()<=261,view.spec_bytes()==raw@.subrange(off as int,off+view.len()),
            view.len()==bytes.len(),view.spec_bytes()==bytes@,valid_utf8(bytes@),is_char_boundary(bytes@,bytes.len() as int),is_char_boundary(bytes@,i as int),
            used<=off,i<=view.len(),g==done.len()<=used+i,tokens(done)==used+i,represents(out,done),
            *writes+i==*old(writes),view.len()<=*old(writes),view.len()<=*old(scans),
            *scans<=*old(scans)<=*scans+i,
            join_parts(done,plain_parts(bytes@.skip(i as int)))==join_parts(p,plain_parts(bytes@)),
        decreases view.len()-i,
    {
        let suffix=view.split_at(i).1;
        let _=suffix.as_bytes();
        let n=charged_length(suffix,scans);
        let ghost t=initial(suffix.spec_bytes().take(n as int));
        proof {
            assert(suffix.spec_bytes().take(n as int) =~= raw@.subrange(off+i,off+i+n));
            assert(bytes@.subrange(i as int,bytes.len() as int) =~= suffix.spec_bytes());
            boundary_subsequence(bytes@,i as int,bytes.len() as int,n as int);
            assert(suffix.spec_bytes().skip(n as int) =~= bytes@.skip(i+n));
            join_one(done,t,plain_parts(bytes@.skip(i+n)));
        }
        append(raw,off+i,n,0,false,out,used+i,g,writes,Ghost(done));
        proof {packed_append(done,t,0);done=done.push(t);}
        i+=n;g+=1;
    }
    proof {assert(bytes@.skip(i as int) =~= Seq::<u8>::empty());assert(done+Seq::empty() =~= done);}
    (used+i,g)
}
}

verus! {
proof fn join_many(p:Pieces,h:Pieces,t:Option<Pieces>)
    ensures join_parts(p+h,t)==join_parts(p,join_parts(h,t)),
{ if let Some(x)=t {assert((p+h)+x =~= p+(h+x));} }

#[verifier::rlimit(100)]
fn pack(raw:&[u8],view:Full,schedule:&segment_schedule::Schedule,out:&mut [Slot;262])
    requires raw.len()==261,view.len()<=261,view.spec_bytes()==raw@.take(view.len() as int),
        segment_schedule::describes(schedule,view.spec_bytes()),
        forall|j:int| 0<=j<262 ==> #[trigger] old(out)@[j]==EMPTY,
    ensures partition(view.spec_bytes()).is_some(),represents(final(out),partition(view.spec_bytes()).unwrap()),
{
    let bytes=view.as_bytes();
    let mut index=0usize; let mut pos=0usize;
    let mut used=0usize; let mut g=0usize;
    let mut writes=261usize; let mut scans=261usize;
    let ghost mut done:Pieces=Seq::empty();
    proof {
        is_char_boundary_start_end_of_seq(bytes@);assert(bytes@.skip(0) =~= bytes@);
        assert(storage(done) =~= Seq::new(261,|_:int| (261int,0u32)));
        if let Some(x)=partition(bytes@) {assert(done+x =~= x);}
    }
    while index<261
        invariant index<=261,raw.len()==261,view.len()<=261,view.spec_bytes()==raw@.take(view.len() as int),
            view.spec_bytes()==bytes@,valid_utf8(bytes@),is_char_boundary(bytes@,bytes.len() as int),view.len()==bytes.len(),
            segment_schedule::describes(schedule,view.spec_bytes()),
            pos<=view.len(),pos<view.len() ==> index<=pos,is_char_boundary(bytes@,pos as int),
            used<=pos,g==done.len()<=used,used==tokens(done),represents(out,done),
            writes+used==261,scans+pos>=261,
            join_parts(done,partition(bytes@.skip(pos as int)))==partition(bytes@),
        decreases 261-index,
    {
        let row=segment_schedule::read(schedule,index);
        index+=1;
        if pos!=index-1 || pos==view.len() {continue;}
        let suffix=view.split_at(pos).1;
        let _=suffix.as_bytes();
        proof {segment_schedule::entry(schedule,bytes@,pos as int);assert(bytes@.subrange(pos as int,bytes.len() as int) =~= suffix.spec_bytes());}
        let n=row.size as usize;
        if n>0 {
            proof {
                assert(suffix.spec_bytes().skip(n as int) =~= bytes@.skip(pos+n));
                boundary_subsequence(bytes@,pos as int,view.len() as int,n as int);
                join_one(done,seq![row.id],partition(bytes@.skip(pos+n)));
            }
            append(raw,pos,n,row.id,true,out,used,g,&mut writes,Ghost(done));
            proof {packed_append(done,seq![row.id],0);done=done.push(seq![row.id]);}
            g+=1;used+=1;pos+=n;
        } else {
            let end=row.end as usize;
            let part=suffix.split_at(end-pos).0;
            proof {
                assert(part.spec_bytes() =~= raw@.subrange(pos as int,end as int));
                boundary_subsequence(bytes@,pos as int,view.len() as int,(end-pos) as int);
                assert(suffix.spec_bytes().skip((end-pos) as int) =~= bytes@.skip(end as int));
            }
            let pair=pack_plain(raw,pos,part,out,used,g,&mut writes,&mut scans,Ghost(done));
            proof {
                let h=plain_parts(part.spec_bytes()).unwrap();
                join_many(done,h,partition(bytes@.skip(end as int)));
                done=done+h;
            }
            used=pair.0;g=pair.1;pos=end;
        }
    }
    proof {assert(bytes@.skip(pos as int) =~= Seq::<u8>::empty());assert(done+Seq::empty() =~= done);}
    super::super::category_cache::fixed_piece::drain(view,&mut scans);
    while writes>0
        invariant raw.len()==261,represents(out,done),
        decreases writes,
    {
        let ghost before=out@;
        store(raw,261,0,false,out,261,261,&mut writes);
        assert forall|j:int| 0<=j<261 implies word(#[trigger] out@[j])==storage(done)[j] by {
            assert(word(before[j])==storage(done)[j]);
        }
    }
}

struct Pinned;
impl PairTable for Pinned {
    #[inline(never)]
    fn get(&self,a:u32,b:u32)->(v:(u32,u32)) {
        bpe_tables::pair(crate::tokenizer::verified_tables::MERGES,a,b,0,151387)
    }
}

pub(crate) fn encode(raw:&[u8],view:Full,schedule:&segment_schedule::Schedule,out:&mut [u32])->(n:usize)
    requires raw.len()==261,old(out).len()==261,view.len()<=261,view.spec_bytes()==raw@.take(view.len() as int),
        segment_schedule::describes(schedule,view.spec_bytes()),
    ensures n<=261,final(out).len()==261,encode_tokens(view.spec_bytes(),261,261)==Ok(final(out)@.take(n as int)),
        forall|j:int| n<=j<261 ==> #[trigger] final(out)@[j]==0,
{
    let mut slots=[EMPTY;262];
    let mut rows=[PairRow{rank:0,token:0,internal:false};261];
    let mut ids=[0u32;261];
    pack(raw,view,schedule,&mut slots);
    let n=encode_partition(&Pinned,&mut slots,&mut rows,&mut ids,
        Ghost(view.spec_bytes()),Ghost(partition(view.spec_bytes()).unwrap()));
    out.copy_from_slice(&ids);
    slots=[EMPTY;262];rows=[PairRow{rank:0,token:0,internal:false};261];ids=[0u32;261];
    core::hint::black_box((&slots,&rows,&ids));
    n
}
}
