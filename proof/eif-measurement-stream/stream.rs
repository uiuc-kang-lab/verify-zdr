use vstd::prelude::*;
use vstd::assert_seqs_equal;

verus! {
type Bytes = Seq<u8>;
type Inputs = (Bytes, Bytes, Bytes, Bytes, Bytes);
type Route = (bool, bool, bool);

#[derive(PartialEq, Eq)]
enum Kind { Kernel, Cmdline, Ramdisk, Signature, Metadata }

struct Section { kind: Kind, header: Bytes, payload: Bytes }

// Replaced by the checker with the routing and counter transitions extracted
// from the Python reader. The specifications below define PCR membership separately.
ROUTING_FROM_READER

spec fn rd_count(sections:Seq<Section>) -> nat
    decreases sections.len(),
{
    if sections.len()==0 {0}
    else {rd_count(sections.drop_last()) + if sections.last().kind==Kind::Ramdisk {1nat}else{0nat}}
}

spec fn selected(k:Kind, earlier:nat, pcr:nat) -> bool {
    if pcr==0 {k==Kind::Kernel || k==Kind::Cmdline || k==Kind::Ramdisk}
    else if pcr==1 {k==Kind::Kernel || k==Kind::Cmdline || (k==Kind::Ramdisk && earlier==0)}
    else {pcr==2 && k==Kind::Ramdisk && earlier>0}
}

spec fn add_if(old:Bytes, block:Bytes, include:bool) -> Bytes {
    if include {old + block} else {old}
}

spec fn account(i:Inputs, block:Bytes, r:Route) -> Inputs {
    (i.0+block, i.1+block, add_if(i.2,block,r.0), add_if(i.3,block,r.1), add_if(i.4,block,r.2))
}

spec fn section_header(i:Inputs, header:Bytes) -> Inputs {
    (i.0+header, i.1+header, i.2, i.3, i.4)
}

spec fn write_chunks(i:Inputs, r:Route, chunks:Seq<Bytes>) -> Inputs
    decreases chunks.len(),
{
    if chunks.len()==0 {i}
    else {account(write_chunks(i,r,chunks.drop_last()),chunks.last(),r)}
}

spec fn joined(chunks:Seq<Bytes>) -> Bytes
    decreases chunks.len(),
{
    if chunks.len()==0 {Seq::empty()} else {joined(chunks.drop_last())+chunks.last()}
}

proof fn chunk_invariant(i:Inputs, r:Route, chunks:Seq<Bytes>)
    ensures write_chunks(i,r,chunks)==account(i,joined(chunks),r),
    decreases chunks.len(),
{
    if chunks.len()>0 {chunk_invariant(i,r,chunks.drop_last());}
    assert_seqs_equal!(write_chunks(i,r,chunks).0 == account(i,joined(chunks),r).0);
    assert_seqs_equal!(write_chunks(i,r,chunks).1 == account(i,joined(chunks),r).1);
    assert_seqs_equal!(write_chunks(i,r,chunks).2 == account(i,joined(chunks),r).2);
    assert_seqs_equal!(write_chunks(i,r,chunks).3 == account(i,joined(chunks),r).3);
    assert_seqs_equal!(write_chunks(i,r,chunks).4 == account(i,joined(chunks),r).4);
}

// A successful bounded read takes the next consecutive bytes and subtracts
// their count. This covers both raw section reads and newc header/data/padding.
spec fn drained(payload:Bytes, chunks:Seq<Bytes>, cursor:nat) -> bool
    decreases chunks.len(),
{
    if chunks.len()==0 {cursor==payload.len()}
    else {
        let n=chunks.first().len();
        &&& cursor+n<=payload.len()
        &&& chunks.first()==payload.subrange(cursor as int,(cursor+n) as int)
        &&& drained(payload,chunks.drop_first(),cursor+n)
    }
}

proof fn join_head(chunks:Seq<Bytes>)
    requires chunks.len()>0,
    ensures joined(chunks)==chunks.first()+joined(chunks.drop_first()),
    decreases chunks.len(),
{
    if chunks.len()>1 {
        join_head(chunks.drop_last());
        assert(chunks.drop_last().drop_first() =~= chunks.drop_first().drop_last());
        assert(chunks.drop_first().last()==chunks.last());
        assert(chunks.drop_last().first()==chunks.first());
        assert(chunks.drop_first().len()>0);
    } else {
        assert(chunks.drop_last() =~= Seq::<Bytes>::empty());
        assert(chunks.drop_first() =~= Seq::<Bytes>::empty());
        assert(chunks.last()==chunks.first());
    }
    assert_seqs_equal!(joined(chunks) == chunks.first()+joined(chunks.drop_first()));
}

proof fn drained_bytes(payload:Bytes,chunks:Seq<Bytes>,cursor:nat)
    requires cursor<=payload.len(), drained(payload,chunks,cursor),
    ensures joined(chunks)==payload.subrange(cursor as int,payload.len() as int),
    decreases chunks.len(),
{
    if chunks.len()>0 {
        join_head(chunks);
        drained_bytes(payload,chunks.drop_first(),cursor+chunks.first().len());
    }
    assert_seqs_equal!(joined(chunks) == payload.subrange(cursor as int,payload.len() as int));
}

spec fn file_bytes(header:Bytes,sections:Seq<Section>) -> Bytes
    decreases sections.len(),
{
    if sections.len()==0 {header} else {
        let s=sections.last();
        file_bytes(header,sections.drop_last())+s.header+s.payload
    }
}

spec fn pcr_bytes(sections:Seq<Section>,pcr:nat) -> Bytes
    decreases sections.len(),
{
    if sections.len()==0 {Seq::empty()} else {
        let pre=sections.drop_last();
        let s=sections.last();
        add_if(pcr_bytes(pre,pcr),s.payload,selected(s.kind,rd_count(pre),pcr))
    }
}

spec fn start(header:Bytes) -> Inputs {
    (header, header.take(header.len() as int-4), Seq::empty(),Seq::empty(),Seq::empty())
}

spec fn record(header:Bytes, sections:Seq<Section>, chunks:Seq<Seq<Bytes>>) -> (Inputs,nat)
    decreases sections.len(),
{
    if sections.len()==0 {(start(header),0)} else {
        let (i,rd)=record(header,sections.drop_last(),chunks.drop_last());
        let s=sections.last();
        let (r,new_rd)=python_route(s.kind,rd);
        (write_chunks(section_header(i,s.header),r,chunks.last()),new_rd)
    }
}

proof fn measured_file(header:Bytes,sections:Seq<Section>,chunks:Seq<Seq<Bytes>>)
    requires header.len()>=4, sections.len()==chunks.len(),
        forall|j:int| 0<=j<sections.len() ==> drained(#[trigger] sections[j].payload,chunks[j],0),
    ensures ({
        let (i,n)=record(header,sections,chunks);
        &&& n==rd_count(sections)
        &&& i.0==file_bytes(header,sections)
        &&& i.1==file_bytes(header.take(header.len() as int-4),sections)
        &&& i.2==pcr_bytes(sections,0)
        &&& i.3==pcr_bytes(sections,1)
        &&& i.4==pcr_bytes(sections,2)
    }),
    decreases sections.len(),
{
    if sections.len()>0 {
        let pre=sections.drop_last();
        let prior_chunks=chunks.drop_last();
        assert forall|j:int| 0<=j<pre.len() implies drained(#[trigger] pre[j].payload,prior_chunks[j],0) by {
            assert(pre[j]==sections[j] && prior_chunks[j]==chunks[j]);
        }
        measured_file(header,pre,prior_chunks);
        let s=sections.last();
        let (i,rd)=record(header,pre,prior_chunks);
        let (r,n)=python_route(s.kind,rd);
        assert(r==(selected(s.kind,rd,0),selected(s.kind,rd,1),selected(s.kind,rd,2)));
        assert(n==rd_count(sections));
        assert(s==sections[sections.len()-1] && chunks.last()==chunks[sections.len()-1]);
        drained_bytes(s.payload,chunks.last(),0);
        assert(s.payload.subrange(0,s.payload.len() as int) =~= s.payload);
        chunk_invariant(section_header(i,s.header),r,chunks.last());
    }
}

spec fn extend(bytes:Bytes, sha384:spec_fn(Bytes) -> Bytes) -> Bytes {
    sha384(Seq::new(48,|_:int|0u8) + sha384(bytes))
}

// Translate a successful comparison against a signed file, CRC and PCR triple
// into a statement on the independent logical layout of the same image.
proof fn signed_measurements(header:Bytes, sections:Seq<Section>, chunks:Seq<Seq<Bytes>>,
                            sha256:spec_fn(Bytes)->Bytes, sha384:spec_fn(Bytes)->Bytes,
                            crc32:spec_fn(Bytes)->u32, file_digest:Bytes, crc:u32,
                            pcr0:Bytes, pcr1:Bytes, pcr2:Bytes)
    requires header.len()>=4, sections.len()==chunks.len(),
        forall|j:int| 0<=j<sections.len() ==> drained(#[trigger] sections[j].payload,chunks[j],0),
        ({
            let i=record(header,sections,chunks).0;
            &&& sha256(i.0)==file_digest
            &&& crc32(i.1)==crc
            &&& extend(i.2,sha384)==pcr0
            &&& extend(i.3,sha384)==pcr1
            &&& extend(i.4,sha384)==pcr2
        }),
    ensures file_digest==sha256(file_bytes(header,sections)),
        crc==crc32(file_bytes(header.take(header.len() as int-4),sections)),
        pcr0==extend(pcr_bytes(sections,0),sha384),
        pcr1==extend(pcr_bytes(sections,1),sha384),
        pcr2==extend(pcr_bytes(sections,2),sha384),
{
    measured_file(header,sections,chunks);
}
} // verus!
