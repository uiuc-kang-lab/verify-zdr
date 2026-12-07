// Included in attestation_document alongside the public field-index lemma.
verus! {
proof fn same_pcr_sequence(bytes:Seq<u8>,first:int,left:Seq<Pcr>,right:Seq<Pcr>)
    requires left.len()==right.len(),pcr_prefix(bytes,first,left),pcr_prefix(bytes,first,right),
    ensures left==right,
    decreases left.len(),
{
    if left.len()>0 {
        reveal(pcr);
        assert(left[0].middle==right[0].middle);
        assert(left[0].span.start==right[0].span.start);
        assert(left[0]==right[0]);
        same_pcr_sequence(bytes,left[0].span.end as int,left.drop_first(),right.drop_first());
        assert forall|i:int| 0<=i<left.len() implies left[i]==right[i] by {
            if i>0 {assert(left.drop_first()[i-1]==left[i] && right.drop_first()[i-1]==right[i]);}
        }
        assert(left =~= right);
    } else {assert(left =~= right);}
}

proof fn unique_pcr_index(bytes:Seq<u8>,first:int,es:Seq<Pcr>,i:int,j:int)
    requires pcr_prefix(bytes,first,es),0<=i<es.len(),0<=j<es.len(),es[i].index==es[j].index,
    ensures i==j,
    decreases es.len(),
{
    if i==0 && j>0 {
        assert(es.drop_first()[j-1].index==es[0].index);
        assert(has_pcr(es.drop_first(),es[0].index));
    } else if j==0 && i>0 {
        assert(es.drop_first()[i-1].index==es[0].index);
        assert(has_pcr(es.drop_first(),es[0].index));
    } else if i>0 && j>0 {
        unique_pcr_index(bytes,es[0].span.end as int,es.drop_first(),i-1,j-1);
    }
}

proof fn pcr_field(bytes:Seq<u8>,first:int,es:Seq<Entry>,c:Claims)->(r:(int,PcrMap))
    requires document(bytes,first,es),claims_match(es,c),
    ensures 0<=r.0<es.len(),es[r.0].key.id==3,pcr_claims(r.1,c),
        pcr_map(bytes,es[r.0].key.span.end as int,r.1.first as int,r.1.end as int,r.1.entries@),
{
    reveal(document); reveal(claims_match); reveal(entry); reveal(value);
    let p=choose|p:PcrMap| field_value(es,3,Value::Pcrs(p)) && pcr_claims(p,c);
    let i=choose|i:int| 0<=i<es.len() && es[i].key.id==3 && es[i].value==Value::Pcrs(p);
    prefix_member(bytes,first,es,i);
    (i,p)
}

pub open spec fn pcr_fields(bytes:Seq<u8>,p:[[u8;48];3])->bool {
    exists|v:ParsedClaims| #[trigger] crate::attestation_acceptance::parsed(bytes,v) && v.pcrs==p
}

pub fn public_pcrs(bytes:&[u8])->(out:Option<[[u8;48];3]>)
    ensures forall|p:[[u8;48];3]| #[trigger] pcr_fields(bytes@,p) == (out==Some(p)),
{
    let d=match decode(bytes) {Some(d)=>d,None=>return None};
    let c=match claims(bytes,&d) {Some(c)=>c,None=>return None};
    let v=materialize(bytes,&c);
    proof {
        assert(crate::attestation_acceptance::parsed(bytes@,v));
        assert(pcr_fields(bytes@,v.pcrs));
        assert forall|p:[[u8;48];3]| #[trigger] pcr_fields(bytes@,p) implies v.pcrs==p by {
            let w=choose|w:ParsedClaims| #[trigger] crate::attestation_acceptance::parsed(bytes@,w) && w.pcrs==p;
            let (other,x)=choose|other:Document,x:Claims|
                document(bytes@,other.first as int,other.entries@) && x.valid(bytes@)
                && claims_match(other.entries@,x) && materialized(bytes@,x,w);
            let (i,a)=pcr_field(bytes@,d.first as int,d.entries@,c);
            let (j,b)=pcr_field(bytes@,other.first as int,other.entries@,x);
            assert(same_entries(d.entries@,other.entries@));
            reveal(document);
            unique_field_index(bytes@,d.first as int,d.entries@,i,j);
            reveal(pcr_map);
            assert(a.first==b.first);
            same_pcr_sequence(bytes@,a.first as int,a.entries@,b.entries@);
            assert forall|k:int| 0<=k<3 implies v.pcrs@[k]==p@[k] by {
                let m=choose|m:int| 0<=m<a.entries@.len() && a.entries@[m].index==k && a.entries@[m].span==c.pcrs@[k];
                let n=choose|n:int| 0<=n<b.entries@.len() && b.entries@[n].index==k && b.entries@[n].span==x.pcrs@[k];
                unique_pcr_index(bytes@,a.first as int,a.entries@,m,n);
                assert(v.pcrs@[k]@ =~= p@[k]@);
            }
            assert(v.pcrs =~= p);
        }
    }
    Some(v.pcrs)
}
}
