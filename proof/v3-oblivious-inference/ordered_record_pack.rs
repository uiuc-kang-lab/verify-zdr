//! At each physical offset, read one schedule row, scan one piece, then store one slot.
use super::*;

verus! {

// Each completed physical position consumes exactly three cursor steps.
// The cursor is erased. Its phase permits only the corresponding kernel.
tracked struct Cursor { step:int }

#[inline(always)]
fn read(schedule:&segment_schedule::Schedule,i:usize,Tracked(flow):Tracked<&mut Cursor>)->(v:segment_schedule::Slot)
    requires i<261,old(flow).step==3*i,
    ensures v==schedule@[i as int],final(flow).step==old(flow).step+1,
{
    let row=segment_schedule::read(schedule,i);
    proof {flow.step=flow.step+1;}
    row
}

#[inline(always)]
fn length(view:Full,scans:&mut usize,Tracked(flow):Tracked<&mut Cursor>)->(n:usize)
    requires 0<*old(scans)<=261,old(flow).step==3*(261-*old(scans))+1,
    ensures final(flow).step==old(flow).step+1,*final(scans)+1==*old(scans),
        view.spec_bytes().len()>0 ==> (0<n<=view.spec_bytes().len() && n==crate::tokenizer::verified_pieces::piece_model(view.spec_bytes())
            && is_char_boundary(view.spec_bytes(),n as int)),
{
    let n=charged_length(view,scans);
    proof {flow.step=flow.step+1;}
    n
}

#[inline(always)]
fn place(raw:&[u8],source:usize,id:u32,literal:bool,out:&mut [Slot;262],at:usize,group:u32,credit:&mut usize,Tracked(flow):Tracked<&mut Cursor>)
    requires *old(credit)<=261,old(flow).step==3*(261-*old(credit))+2,raw.len()==261,*old(credit)>0,
    ensures final(flow).step==old(flow).step+1,*final(credit)+1==*old(credit),
        forall|j:int| 0<=j<262 ==> word(#[trigger] final(out)@[j])==
            if j==at && j<261 {(group as int,if literal {id} else {
                word_value(BYTE_TOKENS@,if source<261 {raw@[source as int] as int} else {0int})})}
            else {word(old(out)@[j])},
{
    store(raw,source,id,literal,out,at,group,credit);
    proof {flow.step=flow.step+1;}
}

// The caller consumed the first row and length scan to identify this piece.
// Added tokens occupy one output slot, but consume one cycle per raw byte.
fn append(raw:&[u8],start:usize,n:usize,id:u32,literal:bool,out:&mut [Slot;262],
    schedule:&segment_schedule::Schedule,view:Full,scans:&mut usize,used:usize,group:usize,credit:&mut usize,Ghost(p):Ghost<Pieces>,Tracked(flow):Tracked<&mut Cursor>)
    requires old(flow).step==3*start+2,*old(credit)+start==261,*old(scans)+start+1==261,raw.len()==261,start+n<=261,0<n,group==p.len()<261,used==tokens(p),
        used+n<=261,*old(scans)+1>=n,*old(credit)>=n,represents(old(out),p),
    ensures ({
        let t=part(raw@,start,n,id,literal);
        &&& final(flow).step==3*(start+n)
        &&& represents(final(out),p.push(t))
        &&& *final(credit)+n==*old(credit) && *final(scans)+n==*old(scans)+1
    }),
{
    let count=if literal {1} else {n};
    let ghost t=part(raw@,start,n,id,literal);
    let mut i=0usize;
    proof {packed_append(p,t,0);widths(p,0);}
    while i<n
        invariant flow.step==if i==0 {3*start+2} else {3*(start+i)},
            *credit+start+i==261,*scans+start+(if i==0 {1int} else {i as int})==261,
            t==part(raw@,start,n,id,literal), count==t.len(),i<=n,count<=n,start+n<=261,used+n<=261,raw.len()==261,
            *credit+i==*old(credit),*scans+(if i>0 {i-1} else {0})==*old(scans),*old(scans)+1>=n,*old(credit)>=n,group==p.len()<261,used==tokens(p),
            represents(old(out),p),word(out@[261])==word(old(out)@[261]),
            forall|j:int| 0<=j<261 ==> word(#[trigger] out@[j])==
                if used<=j<used+i && j<used+count {(group as int,t[j-used])} else {word(old(out)@[j])},
        decreases n-i,
    {
        if i>0 {
            let _=read(schedule,start+i,Tracked(flow));
            core::hint::black_box(length(view,scans,Tracked(flow)));
        }
        proof {
          if i<count {
            if literal {assert(i==0);assert(t[i as int]==id);}
            else {
                assert(raw@.subrange(start as int,start+n)[i as int]==raw@[start+i]);
                assert(t[i as int]==word_value(BYTE_TOKENS@,raw@[start+i] as int));
            }
          }
        }
        let at=pick(i<count,used+i,261);
        place(raw,start+i,id,literal,out,at,group as u32,credit,Tracked(flow));
        proof {if i<count {assert(word(out@[used+i])==(group as int,t[i as int]));}}
        i+=1;
    }
    assert forall|j:int| 0<=j<261 implies word(#[trigger] out@[j])==storage(p.push(t))[j] by {
        if used<=j<used+count {
            assert(packed(p.push(t),0)[j]==labelled(t,group as int)[j-used]);
        }
    }
}

#[verifier::rlimit(80)]
fn pack_plain(raw:&[u8],off:usize,view:Full,out:&mut [Slot;262],
    schedule:&segment_schedule::Schedule,used:usize,group:usize,writes:&mut usize,scans:&mut usize,Ghost(p):Ghost<Pieces>,Tracked(flow):Tracked<&mut Cursor>)
    ->(result:(usize,usize))
    requires 0<view.len(),old(flow).step==3*off+1,*old(writes)+off==261,*old(scans)+off==261,raw.len()==261,off+view.len()<=261,view.spec_bytes()==raw@.subrange(off as int,off+view.len()),
        used==tokens(p),p.len()==group<=used,used<=off,represents(old(out),p),
        view.len()<=*old(writes),view.len()<=*old(scans),
    ensures plain_parts(view.spec_bytes()).is_some(),({
        let done=p+plain_parts(view.spec_bytes()).unwrap();
        &&& final(flow).step==3*(off+view.len())
        &&& represents(final(out),done)
        &&& result.0==used+view.len() && result.0==tokens(done) && result.1==done.len()<=result.0
        &&& *final(writes)+view.len()==*old(writes)
        &&& *final(scans)+view.len()==*old(scans)
    }),
{
    let bytes=view.as_bytes();
    let mut i=0usize; let mut g=group;
    let ghost mut done=p;
    proof {is_char_boundary_start_end_of_seq(view.spec_bytes());assert(bytes@.skip(0) =~= bytes@);}
    while i<view.len()
        invariant 0<view.len(),flow.step==if i==0 {3*off+1} else {3*(off+i)},
            *writes+off+i==261,*scans+off+i==261,raw.len()==261,off+view.len()<=261,view.spec_bytes()==raw@.subrange(off as int,off+view.len()),
            view.len()==bytes.len(),view.spec_bytes()==bytes@,valid_utf8(bytes@),is_char_boundary(bytes@,bytes.len() as int),is_char_boundary(bytes@,i as int),
            used<=off,i<=view.len(),g==done.len()<=used+i,tokens(done)==used+i,represents(out,done),
            *writes+i==*old(writes),view.len()<=*old(writes),view.len()<=*old(scans),
            *scans+i==*old(scans),
            join_parts(done,plain_parts(bytes@.skip(i as int)))==join_parts(p,plain_parts(bytes@)),
        decreases view.len()-i,
    {
        // The outer loop has already read the segment's first row.
        if i>0 {let _=read(schedule,off+i,Tracked(flow));}
        let suffix=view.split_at(i).1;
        let _=suffix.as_bytes();
        let n=length(suffix,scans,Tracked(flow));
        let ghost t=initial(suffix.spec_bytes().take(n as int));
        proof {
            assert(suffix.spec_bytes().take(n as int) =~= raw@.subrange(off+i,off+i+n));
            assert(bytes@.subrange(i as int,bytes.len() as int) =~= suffix.spec_bytes());
            boundary_subsequence(bytes@,i as int,bytes.len() as int,n as int);
            assert(suffix.spec_bytes().skip(n as int) =~= bytes@.skip(i+n));
            join_one(done,t,plain_parts(bytes@.skip(i+n)));
        }
        append(raw,off+i,n,0,false,out,schedule,view,scans,used+i,g,writes,Ghost(done),Tracked(flow));
        proof {packed_append(done,t,0);done=done.push(t);}
        i+=n;g+=1;
    }
    proof {assert(bytes@.skip(i as int) =~= Seq::<u8>::empty());assert(done+Seq::empty() =~= done);}
    (used+i,g)
}

#[verifier::rlimit(100)]
pub(super) fn pack(raw:&[u8],view:Full,schedule:&segment_schedule::Schedule,out:&mut [Slot;262])
    requires raw.len()==261,view.len()<=261,view.spec_bytes()==raw@.take(view.len() as int),
        segment_schedule::describes(schedule,view.spec_bytes()),
        forall|j:int| 0<=j<262 ==> #[trigger] old(out)@[j]==EMPTY,
    ensures partition(view.spec_bytes()).is_some(),represents(final(out),partition(view.spec_bytes()).unwrap()),
{
    let bytes=view.as_bytes();
    let mut pos=0usize;
    let mut used=0usize; let mut g=0usize;
    let tracked mut cursor=Cursor{step:0};
    let mut writes=261usize; let mut scans=261usize;
    let ghost mut done:Pieces=Seq::empty();
    proof {
        is_char_boundary_start_end_of_seq(bytes@);assert(bytes@.skip(0) =~= bytes@);
        assert(storage(done) =~= Seq::new(261,|_:int| (261int,0u32)));
        if let Some(x)=partition(bytes@) {assert(done+x =~= x);}
    }
    while pos<view.len()
        invariant raw.len()==261,view.len()<=261,view.spec_bytes()==raw@.take(view.len() as int),
            view.spec_bytes()==bytes@,valid_utf8(bytes@),is_char_boundary(bytes@,bytes.len() as int),view.len()==bytes.len(),
            segment_schedule::describes(schedule,view.spec_bytes()),
            pos<=view.len(),is_char_boundary(bytes@,pos as int),
            used<=pos,g==done.len()<=used,used==tokens(done),represents(out,done),
            writes+pos==261,scans+pos==261,cursor.step==3*pos,
            join_parts(done,partition(bytes@.skip(pos as int)))==partition(bytes@),
        decreases 261-pos,
    {
        let row=read(schedule,pos,Tracked(&mut cursor));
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
            core::hint::black_box(length(view,&mut scans,Tracked(&mut cursor)));
            append(raw,pos,n,row.id,true,out,schedule,view,&mut scans,used,g,&mut writes,Ghost(done),Tracked(&mut cursor));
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
            let pair=pack_plain(raw,pos,part,out,schedule,used,g,&mut writes,&mut scans,Ghost(done),Tracked(&mut cursor));
            proof {
                let h=plain_parts(part.spec_bytes()).unwrap();
                join_many(done,h,partition(bytes@.skip(end as int)));
                done=done+h;
            }
            used=pair.0;g=pair.1;pos=end;
        }
    }
    proof {assert(bytes@.skip(pos as int) =~= Seq::<u8>::empty());assert(done+Seq::empty() =~= done);}
    // Finish the physical schedule even for an empty or short input.
    while writes>0
        invariant raw.len()==261,represents(out,done),scans==writes<=261,cursor.step==3*(261-writes),
        decreases writes,
    {
        let ghost before=out@;
        let _=read(schedule,261-writes,Tracked(&mut cursor));
        core::hint::black_box(length(view,&mut scans,Tracked(&mut cursor)));
        place(raw,261,0,false,out,261,261,&mut writes,Tracked(&mut cursor));
        assert forall|j:int| 0<=j<261 implies word(#[trigger] out@[j])==storage(done)[j] by {
            assert(word(before[j])==storage(done)[j]);
        }
    }
    proof {assert(cursor.step==783);}
}
}
