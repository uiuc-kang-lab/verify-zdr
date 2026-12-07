//! Physical-position caller for the record-wide token reducer.
use super::*;

verus! {
// The current plain segment ends at stop. The rest of the record resumes
// ordinary added-token recognition there.
spec fn remaining(text:Seq<u8>, pos:int, stop:int)->Option<Pieces> {
    match plain_parts(text.subrange(pos,stop)) {
        None=>None, Some(p)=>join_parts(p,partition(text.skip(stop))),
    }
}

proof fn segment_boundary(text:Seq<u8>,pos:int)
    requires 0<=pos<=text.len(),
    ensures remaining(text,pos,pos)==partition(text.skip(pos)),
{
    assert(text.subrange(pos,pos) =~= Seq::<u8>::empty());
    if let Some(p)=partition(text.skip(pos)) {assert(Seq::empty()+p =~= p);}
}

proof fn after_plain(text:Seq<u8>,pos:int,end:int,n:int)
    requires 0<=pos<end<=text.len(), 0<n<=end-pos,
        crate::tokenizer::verified_pieces::piece_model(text.subrange(pos,end))==n,
    ensures remaining(text,pos,end)==join_parts(seq![initial(text.subrange(pos,pos+n))],
            remaining(text,pos+n,end)),
{
    let bytes=text.subrange(pos,end);
    assert(bytes.take(n) =~= text.subrange(pos,pos+n));
    assert(bytes.skip(n) =~= text.subrange(pos+n,end));
    if let Some(p)=plain_parts(bytes.skip(n)) {
        if let Some(t)=partition(text.skip(end)) {
            let h=seq![initial(bytes.take(n))];
            assert((h+p)+t =~= h+(p+t));
        }
    }
}

spec fn pending(raw:Seq<u8>, pos:int, end:int, literal_end:int, group:int)->Seq<Word> {
    if literal_end<=pos<end {labelled(initial(raw.subrange(pos,end)),group)}
    else {Seq::empty()}
}

proof fn take_byte(raw:Seq<u8>,pos:int,end:int,group:int)
    requires 0<=pos<end<=raw.len(),
    ensures labelled(initial(raw.subrange(pos,end)),group)==
        seq![(group,word_value(BYTE_TOKENS@,raw[pos] as int))]+
        pending(raw,pos+1,end,0,group),
{
    let v=labelled(initial(raw.subrange(pos,end)),group);
    let tail=pending(raw,pos+1,end,0,group);
    assert forall|i:int| 0<=i<tail.len() implies #[trigger] tail[i]==v[i+1] by {}
    assert(v =~= seq![v[0]]+tail);
}

#[verifier::rlimit(150)]
#[inline(never)]
pub(super) fn pack(raw: &[u8], view: Full, schedule: &segment_schedule::Schedule,
                   out: &mut [Slot;262])
    requires raw.len()==261, view.len()<=261, view.spec_bytes()==raw@.take(view.len() as int),
        segment_schedule::describes(schedule,view.spec_bytes()),
        forall|j:int| 0<=j<262 ==> #[trigger] old(out)@[j]==EMPTY,
    ensures partition(view.spec_bytes()).is_some(),represents(final(out),partition(view.spec_bytes()).unwrap()),
{
    let ghost mut done:Pieces=Seq::empty();
    let ghost mut filled:Seq<Word>=Seq::empty();
    let mut pos = 0usize;
    let mut piece_end = 0usize;
    let mut segment_end = 0usize;
    let mut literal_end = 0usize;
    let mut group = 0usize;
    let mut groups = 0usize;
    let mut used = 0usize;
    let mut scans = 261usize;
    let mut writes = 261usize;
    let bytes = view.as_bytes();
    proof {
        is_char_boundary_start_end_of_seq(bytes@);
        segment_boundary(bytes@,0);
        assert(bytes@.skip(0) =~= bytes@);
        if let Some(p)=partition(bytes@) {assert(done+p =~= p);}
    }
    while pos < 261
        invariant pos<=261, raw.len()==261, view.len()<=261, bytes@==view.spec_bytes(),
            view.len()==bytes.len(), bytes@==raw@.take(bytes.len() as int), valid_utf8(bytes@),
            is_char_boundary(bytes@,bytes.len() as int), literal_end<=pos || literal_end==piece_end, segment_schedule::describes(schedule,bytes@),
            piece_end<=segment_end<=view.len(), literal_end<=piece_end,
            is_char_boundary(bytes@,piece_end as int), is_char_boundary(bytes@,segment_end as int),
            pos<=piece_end || piece_end==view.len(),
            groups<=pos, group<=groups, used<=pos, scans+pos==261, writes+pos==261,
            join_parts(done,remaining(bytes@,piece_end as int,segment_end as int))==partition(bytes@),
            done.len()==groups, filled.len()==used,
            packed(done,0)==filled+pending(raw@,pos as int,piece_end as int,literal_end as int,group as int),
            word(out@[261])==(261int,0u32),
            forall|j:int| 0<=j<261 ==> word(#[trigger] out@[j])==
                if j<filled.len() {filled[j]} else {(261int,0u32)},
        decreases 261-pos,
    {
        let ghost previous_segment=segment_end as int;
        let row = segment_schedule::read(schedule,pos);
        let active = pos < view.len();
        let start = active & (pos == piece_end);
        let new_segment = start & (pos == segment_end);
        let literal = new_segment & (row.size != 0);
        let plain = start & !literal;
        proof {
            if new_segment {
                segment_schedule::entry(schedule,bytes@,pos as int);
                valid_utf8_split(bytes@,pos as int);
                assert(bytes@.skip(pos as int) =~= bytes@.subrange(pos as int,bytes.len() as int));
            }
        }
        segment_end = pick(new_segment, pick(literal,pos+row.size as usize,row.end as usize),segment_end);
        // Continuation bytes and padding use the valid empty view [0,0).
        let begin = pick(plain,pos,0);
        let end = pick(plain,segment_end,0);
        proof {
            if literal {
                assert(bytes@.skip(pos as int).skip(row.size as int) =~= bytes@.skip(pos+row.size));
                boundary_subsequence(bytes@,pos as int,bytes.len() as int,row.size as int);
            } else if new_segment {
                boundary_subsequence(bytes@,pos as int,bytes.len() as int,row.end-pos);
            }
        }
        let prefix = view.split_at(end).0;
        proof {
            valid_utf8_split(bytes@,end as int);
            is_char_boundary_start_end_of_seq(prefix.spec_bytes());
            if plain {
                is_char_boundary_iff_not_is_continuation_byte(bytes@,begin as int);
                is_char_boundary_iff_not_is_continuation_byte(prefix.spec_bytes(),begin as int);
            }
        }
        let window = prefix.split_at(begin).1;
        let width = charged_length(window,&mut scans);
        proof {
            if plain {
                valid_utf8_split(prefix.spec_bytes(),begin as int);
                assert(window.spec_bytes() =~= bytes@.subrange(pos as int,end as int));
                boundary_subsequence(bytes@,pos as int,end as int,width as int);
            }
        }
        let plain_width = pick(plain,width,0);
        piece_end = pick(start,pos+pick(literal,row.size as usize,plain_width),piece_end);
        let emit = active & (pos >= literal_end);
        literal_end = pick(literal,piece_end,literal_end);
        group = pick(start,groups,group);
        proof {
            if start {
                let t=if literal {seq![row.id]} else {initial(raw@.subrange(pos as int,piece_end as int))};
                assert(bytes@.subrange(pos as int,piece_end as int) =~= raw@.subrange(pos as int,piece_end as int));
                if new_segment {
                    segment_boundary(bytes@,pos as int);
                    let suffix=bytes@.skip(pos as int);
                    if literal {
                        segment_boundary(bytes@,piece_end as int);
                        assert(suffix.skip(row.size as int) =~= bytes@.skip(piece_end as int));
                    } else {
                        assert(suffix.take(segment_end-pos) =~= bytes@.subrange(pos as int,segment_end as int));
                        assert(suffix.skip(segment_end-pos) =~= bytes@.skip(segment_end as int));
                        assert(partition(suffix)==remaining(bytes@,pos as int,segment_end as int));
                    }
                }
                if plain { after_plain(bytes@,pos as int,segment_end as int,width as int); }
                assert(remaining(bytes@,pos as int,previous_segment)==
                    join_parts(seq![t],remaining(bytes@,piece_end as int,segment_end as int)));
                join_one(done,t,remaining(bytes@,piece_end as int,segment_end as int));
                packed_append(done,t,0);
                assert(packed(done,0) =~= filled);
                done=done.push(t);
            }
            if emit {
                let value=if literal {row.id} else {word_value(BYTE_TOKENS@,raw@[pos as int] as int)};
                if !literal {take_byte(raw@,pos as int,piece_end as int,group as int);}
                let next=filled.push((group as int,value));
                assert(packed(done,0) =~= next+pending(raw@,pos+1,piece_end as int,literal_end as int,group as int));
                filled=next;
            }
        }
        groups += start as usize;
        store(raw,pos,row.id,literal,out,pick(emit,used,261),group as u32,&mut writes);
        used += emit as usize;
        pos += 1;
    }
    proof {
        segment_boundary(bytes@,piece_end as int);
        assert(bytes@.skip(piece_end as int) =~= Seq::<u8>::empty());
        assert(done+Seq::empty() =~= done);
        widths(done,0);
        assert(packed(done,0) =~= filled);
        assert forall|j:int| 0<=j<261 implies word(#[trigger] out@[j])==storage(done)[j] by {}
    }
}
}
