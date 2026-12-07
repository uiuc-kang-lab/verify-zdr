// Included in the staged service document parser.
verus! {
proof fn same_bundle_spans(b:Seq<u8>,at:int,x:Seq<Span>,y:Seq<Span>)
    requires x.len()==y.len(),bundle_prefix(b,at,x),bundle_prefix(b,at,y),
    ensures x==y,
    decreases x.len(),
{
    if x.len()>0 {
        reveal(certificate);
        assert(x[0].start==y[0].start);
        assert(x[0]==y[0]);
        same_bundle_spans(b,x[0].end as int,x.drop_first(),y.drop_first());
        assert forall|i:int| 0<=i<x.len() implies x[i]==y[i] by {
            if i>0 {assert(x.drop_first()[i-1]==x[i] && y.drop_first()[i-1]==y[i]);}
        }
    }
    assert(x =~= y);
}

proof fn matching_field(b:Seq<u8>,f:int,es:Seq<Entry>,id:u8,v:Value)->(i:int)
    requires document(b,f,es),field_value(es,id,v),
    ensures 0<=i<es.len(),es[i].key.id==id,value(b,id,es[i].key.span.end as int,es[i].end as int,v),
{
    let i=choose|i:int| 0<=i<es.len() && es[i].key.id==id && es[i].value==v;
    reveal(document); reveal(entry);
    prefix_member(b,f,es,i);
    i
}

proof fn same_value_start(b:Seq<u8>,f:int,x:Seq<Entry>,g:int,y:Seq<Entry>,id:u8,v:Value,w:Value)->(at:int)
    requires document(b,f,x),document(b,g,y),same_entries(x,y),field_value(x,id,v),field_value(y,id,w),
    ensures exists|end:int| #[trigger] value(b,id,at,end,v) && value(b,id,at,end,w),
{
    let i=matching_field(b,f,x,id,v);
    let j=matching_field(b,g,y,id,w);
    reveal(document);
    unique_field_index(b,f,x,i,j);
    x[i].key.span.end as int
}

proof fn same_path_fields(b:Seq<u8>,f:int,x:Seq<Entry>,c:Claims,g:int,y:Seq<Entry>,d:Claims)
    requires document(b,f,x),document(b,g,y),same_entries(x,y),claims_match(x,c),claims_match(y,d),
    ensures c.timestamp==d.timestamp,c.certificate==d.certificate,c.cabundle@==d.cabundle@,
{
    reveal(claims_match); reveal(value); reveal(certificate);
    let t=same_value_start(b,f,x,g,y,1,Value::Uint(c.timestamp),Value::Uint(d.timestamp));
    let at=same_value_start(b,f,x,g,y,4,Value::Bytes(c.certificate),Value::Bytes(d.certificate));
    let a=choose|a:Bundle| field_value(x,5,Value::Bundle(a)) && a.entries@==c.cabundle@;
    let z=choose|z:Bundle| field_value(y,5,Value::Bundle(z)) && z.entries@==d.cabundle@;
    let h=same_value_start(b,f,x,g,y,5,Value::Bundle(a),Value::Bundle(z));
    reveal(bundle);
    assert(a.first==z.first && a.entries@.len()==z.entries@.len());
    same_bundle_spans(b,a.first as int,a.entries@,z.entries@);
}

pub open spec fn path_input(v:ParsedClaims)->(u64,Seq<u8>,Seq<Seq<u8>>) {
    (v.timestamp,v.certificate@,v.cabundle@.map(|_:int,x:&[u8]| x@))
}

pub fn public_path_fields(bytes:&[u8])->(out:Option<ParsedClaims<'_>>)
    ensures out matches Some(v) ==> crate::attestation_acceptance::parsed(bytes@,v),
        forall|v:ParsedClaims| #[trigger] crate::attestation_acceptance::parsed(bytes@,v)
            ==> (out matches Some(w) && path_input(v)==path_input(w)),
{
    let d=match decode(bytes) {Some(d)=>d,None=>return None};
    let c=match claims(bytes,&d) {Some(c)=>c,None=>return None};
    let w=materialize(bytes,&c);
    proof {
        assert forall|v:ParsedClaims| #[trigger] crate::attestation_acceptance::parsed(bytes@,v)
            implies path_input(v)==path_input(w) by {
            let (other,x)=choose|other:Document,x:Claims| document(bytes@,other.first as int,other.entries@)
                && x.valid(bytes@) && claims_match(other.entries@,x) && materialized(bytes@,x,v);
            same_path_fields(bytes@,d.first as int,d.entries@,c,other.first as int,other.entries@,x);
            assert(path_input(v).2 =~= path_input(w).2);
        }
    }
    Some(w)
}
}
