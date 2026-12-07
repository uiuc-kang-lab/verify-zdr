// Included in the staged attestation_document module to use its grammar lemmas.
verus! {
pub open spec fn report_field(bytes:Seq<u8>,data:[u8;32])->bool {
    exists|first:int,es:Seq<Entry>,c:Claims| #[trigger] document(bytes,first,es)
        && #[trigger] claims_match(es,c) && c.valid(bytes) && data@==c.report_data.view(bytes)
}

proof fn unique_field_index(bytes:Seq<u8>,first:int,es:Seq<Entry>,i:int,j:int)
    requires prefix(bytes,first,es),0<=i<es.len(),0<=j<es.len(),es[i].key.id==es[j].key.id,
    ensures i==j,
    decreases es.len(),
{
    if i==0 && j>0 {
        assert(es.drop_first()[j-1].key.id==es[0].key.id);
        assert(has_field(es.drop_first(),es[0].key.id));
    } else if j==0 && i>0 {
        assert(es.drop_first()[i-1].key.id==es[0].key.id);
        assert(has_field(es.drop_first(),es[0].key.id));
    } else if i>0 && j>0 {
        unique_field_index(bytes,es[0].end as int,es.drop_first(),i-1,j-1);
    }
}

proof fn report_end(bytes:Seq<u8>,first:int,es:Seq<Entry>,c:Claims)->(i:int)
    requires document(bytes,first,es),claims_match(es,c),
    ensures 0<=i<es.len(),es[i].key.id==6,es[i].end==c.report_data.end,
{
    reveal(document); reveal(claims_match); reveal(entry); reveal(value);
    let i=choose|i:int| 0<=i<es.len() && es[i].key.id==6 && es[i].value==Value::Bytes(c.report_data);
    prefix_member(bytes,first,es,i);
    i
}

pub fn public_report(bytes:&[u8])->(out:Option<[u8;32]>)
    ensures forall|b:[u8;32]| #[trigger] report_field(bytes@,b) == (out==Some(b)),
{
    let d=match decode(bytes) {Some(d)=>d,None=>return None};
    let c=match claims(bytes,&d) {Some(c)=>c,None=>return None};
    let data=report_data(bytes,&c);
    proof {
        assert(report_field(bytes@,data));
        assert forall|b:[u8;32]| #[trigger] report_field(bytes@,b) implies b==data by {
            let (f,es,x)=choose|f:int,es:Seq<Entry>,x:Claims| #[trigger] document(bytes@,f,es)
                && #[trigger] claims_match(es,x) && x.valid(bytes@) && b@==x.report_data.view(bytes@);
            let i=report_end(bytes@,d.first as int,d.entries@,c);
            let j=report_end(bytes@,f,es,x);
            assert(same_entries(d.entries@,es));
            reveal(document);
            unique_field_index(bytes@,d.first as int,d.entries@,i,j);
            assert(x.report_data.end==c.report_data.end);
            assert(b@ =~= data@);
        }
    }
    Some(data)
}
}
