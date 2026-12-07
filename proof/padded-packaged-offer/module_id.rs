// This verification observer is staged inside attestation_document so it
// can reuse the original field lookup without exporting it in the release.
use super::*;
use crate::{attestation_parser as cose, padded_report_issuance as issue};

verus! {
pub open spec fn identifies(bytes:Seq<u8>,s:Span)->bool {
    exists|first:int,es:Seq<Entry>,i:int| #[trigger] document(bytes,first,es)
        && 0<=i<es.len() && #[trigger] es[i].key.id==0 && es[i].value==Value::Text(s)
}
pub open spec fn id_bytes(bytes:Seq<u8>)->Seq<u8> {
    let s=choose|s:Span| identifies(bytes,s);
    s.view(bytes)
}

proof fn unique_field(bytes:Seq<u8>,first:int,es:Seq<Entry>,i:int,j:int)
    requires prefix(bytes,first,es),0<=i<es.len(),0<=j<es.len(),es[i].key.id==es[j].key.id,
    ensures i==j,
    decreases es.len(),
{
    if i==0 && j>0 {
        assert(es.drop_first()[j-1]==es[j]);
        assert(has_field(es.drop_first(),es[0].key.id));
    } else if j==0 && i>0 {
        assert(es.drop_first()[i-1]==es[i]);
        assert(has_field(es.drop_first(),es[0].key.id));
    } else if i>0 && j>0 {
        unique_field(bytes,es[0].end as int,es.drop_first(),i-1,j-1);
    }
}

pub fn extract(bytes:&[u8])->(result:Option<&[u8]>)
    ensures match result {
        Some(id)=>id@==id_bytes(bytes@) && 0<id@.len()<=256 && utf8_from(id@,0)
            && forall|s:Span| #[trigger] identifies(bytes@,s) ==> id@==s.view(bytes@),
        None=>!(exists|first:int,es:Seq<Entry>| document(bytes@,first,es)),
    },
{
    let d=decode(bytes)?;
    let i=find_entry(bytes,&d,0)?;
    proof {reveal(value);}
    let s=match &d.entries[i].value { Value::Text(s)=>*s, _=>return None };
    proof {
        reveal(document);
        assert(identifies(bytes@,s));
        assert forall|t:Span| #[trigger] identifies(bytes@,t) implies s==t by {
            let (first,es,j)=choose|first:int,es:Seq<Entry>,j:int| #[trigger] document(bytes@,first,es)
                && 0<=j<es.len() && #[trigger] es[j].key.id==0 && es[j].value==Value::Text(t);
            assert(same_entries(d.entries@,es));
            unique_field(bytes@,d.first as int,d.entries@,i as int,j);
            prefix_member(bytes@,first,es,j);
            reveal(entry);
            assert(string(bytes@,es[j].key.span.end as int,3,t));
            assert(s.start==t.start && s.end==t.end);
        }
        let t=choose|t:Span| identifies(bytes@,t);
        assert(s==t);
    }
    Some(s.bytes(bytes))
}

// Each reached report row can be linked to any registration for its signed
// module ID. Two distinct candidate epochs require two rows sharing the ID.
pub proof fn registered_origin<'a,E>(observed:cose::Envelope, epoch:E, doc:Seq<u8>, issued:cose::Envelope<'a>,
    registry:Seq<(Seq<u8>,E)>, issuer:int, expected:int)
    requires issue::explains(issue::Input::Report(epoch,doc,issued),observed),
        0<=issuer<registry.len(),0<=expected<registry.len(),
        registry[issuer]==(id_bytes(issued.payload@),epoch),
        registry[expected].0==id_bytes(observed.payload@),
    ensures registry[expected].1==epoch || (issuer!=expected &&
        registry[issuer].0==registry[expected].0 && registry[issuer].1!=registry[expected].1),
{}
}
