
verus! {
pub open spec fn request_plain(record:Seq<u8>,cap:u32)->Seq<u8> {
    seq![0u8,0u8,(record.len()/256) as u8,(record.len()%256) as u8]+record+
        Seq::new((9+cap-record.len()) as nat,|_:int| 0u8)
}
pub proof fn request_encoding(p:Seq<u8>,record:Seq<u8>,cap:u32)
    requires codec::formatted(p,record,cap,false),
    ensures p==request_plain(record,cap),
{
    assert(p[2] as int==record.len()/256 && p[3] as int==record.len()%256);
    let q=request_plain(record,cap);
    assert(p =~= q) by {
        assert forall|i:int| 0<=i<p.len() implies p[i]==#[trigger] q[i] by {
            if 4<=i<4+record.len() {assert(p.subrange(4,4+record.len() as int)[i-4]==p[i]);}
        }
    }
}
}
