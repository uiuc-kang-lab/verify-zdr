//! Equality of the claims determined by an accepted Nitro payload's original octets.
use vstd::prelude::*;
use crate::{attestation_document as d,attestation_acceptance as accept};
verus! {
proof fn header(b:Seq<u8>,p:int,t:int,a:int,u:int,c:int,v:int)
    requires d::header(b,p,t,a,u),d::header(b,p,t,c,v),
    ensures a==c,u==v,
{}
proof fn string(b:Seq<u8>,p:int,t:int,a:d::Span,c:d::Span)
    requires d::string(b,p,t,a),d::string(b,p,t,c),
    ensures a==c,
{header(b,p,t,a.end as int-a.start as int,a.start as int,c.end as int-c.start as int,c.start as int);}
proof fn name(i:u8,j:u8)
    requires i<9,j<9,d::name(i)==d::name(j),
    ensures i==j,
{
  if i==0 {} else if i==1 {} else if i==2 {} else if i==3 {} else if i==4 {}
  else if i==5 {} else if i==6 {} else if i==7 {} else {}
}
proof fn key(b:Seq<u8>,at:int,a:d::Key,c:d::Key)
    requires d::key(b,at,a),d::key(b,at,c),
    ensures a==c,
{string(b,at,3,a.span,c.span);name(a.id,c.id);}
proof fn pcrs(b:Seq<u8>,first:int,a:Seq<d::Pcr>,c:Seq<d::Pcr>)
    requires d::pcr_prefix(b,first,a),d::pcr_prefix(b,first,c),a.len()==c.len(),
    ensures a==c,
    decreases a.len(),
{
    if a.len()>0 {
        reveal(d::pcr);
        let x=a[0];let y=c[0];
        header(b,first,0,x.index as int,x.middle as int,y.index as int,y.middle as int);
        string(b,x.middle as int,2,x.span,y.span);
        assert(x==y);
        pcrs(b,x.span.end as int,a.drop_first(),c.drop_first());
        assert(a =~= c) by {assert forall|i:int| 0<=i<a.len() implies a[i]==c[i] by {
            if i>0 {assert(a[i]==a.drop_first()[i-1] && c[i]==c.drop_first()[i-1]);}
        }}
    } else {assert(a =~= c);}
}
proof fn certificates(b:Seq<u8>,first:int,a:Seq<d::Span>,c:Seq<d::Span>)
    requires d::bundle_prefix(b,first,a),d::bundle_prefix(b,first,c),a.len()==c.len(),
    ensures a==c,
    decreases a.len(),
{
    if a.len()>0 {
        reveal(d::certificate);
        string(b,first,2,a[0],c[0]);
        certificates(b,a[0].end as int,a.drop_first(),c.drop_first());
        assert(a =~= c) by {assert forall|i:int| 0<=i<a.len() implies a[i]==c[i] by {
           if i>0 {assert(a[i]==a.drop_first()[i-1] && c[i]==c.drop_first()[i-1]);}
        }}
    } else {assert(a =~= c);}
}
pub enum Field {Text(d::Span),Uint(u64),Pcrs(Seq<d::Pcr>),Bytes(d::Span),Bundle(Seq<d::Span>),Null}
pub open spec fn view(value:d::Value)->Field {
    match value {
        d::Value::Text(s)=>Field::Text(s),d::Value::Uint(x)=>Field::Uint(x),
        d::Value::Pcrs(p)=>Field::Pcrs(p.entries@),d::Value::Bytes(s)=>Field::Bytes(s),
        d::Value::Bundle(a)=>Field::Bundle(a.entries@),d::Value::Null=>Field::Null,
    }
}
proof fn value(b:Seq<u8>,id:u8,at:int,e:int,x:d::Value,f:int,y:d::Value)
    requires d::value(b,id,at,e,x),d::value(b,id,at,f,y),
    ensures e==f,view(x)==view(y),
{
    reveal(d::value);reveal(d::certificate);reveal(d::pcr_map);reveal(d::bundle);
    match x {
      d::Value::Text(a)=>{assert(y is Text);string(b,at,3,a,y->Text_0);},
      d::Value::Uint(a)=>{assert(y is Uint);header(b,at,0,a as int,e,y->Uint_0 as int,f);},
      d::Value::Bytes(a)=>{assert(y is Bytes);string(b,at,2,a,y->Bytes_0);},
      d::Value::Pcrs(a)=>{assert(y is Pcrs);let c=y->Pcrs_0;
        header(b,at,5,a.entries@.len() as int,a.first as int,c.entries@.len() as int,c.first as int);
        pcrs(b,a.first as int,a.entries@,c.entries@);},
      d::Value::Bundle(a)=>{assert(y is Bundle);let c=y->Bundle_0;
        header(b,at,4,a.entries@.len() as int,a.first as int,c.entries@.len() as int,c.first as int);
        certificates(b,a.first as int,a.entries@,c.entries@);},
      d::Value::Null=>{},
    }
}
proof fn same(b:Seq<u8>,first:int,a:Seq<d::Entry>,c:Seq<d::Entry>,i:int)
    requires d::prefix(b,first,a),d::prefix(b,first,c),a.len()==c.len(),0<=i<a.len(),
    ensures a[i].key==c[i].key,view(a[i].value)==view(c[i].value),
    decreases i,
{
    reveal(d::entry);let x=a[0];let y=c[0];key(b,first,x.key,y.key);
    value(b,x.key.id,x.key.span.end as int,x.end as int,x.value,y.end as int,y.value);
    if i>0 {same(b,x.end as int,a.drop_first(),c.drop_first(),i-1);}
}
proof fn unique_id(b:Seq<u8>,first:int,a:Seq<d::Entry>,i:int,j:int)
    requires d::prefix(b,first,a),0<=i<a.len(),0<=j<a.len(),a[i].key.id==a[j].key.id,
    ensures i==j,
    decreases a.len(),
{
    let tail=a.drop_first();
    if i==0 && j>0 {assert(tail[j-1].key.id==a[0].key.id);assert(d::has_field(tail,a[0].key.id));}
    if j==0 && i>0 {assert(tail[i-1].key.id==a[0].key.id);assert(d::has_field(tail,a[0].key.id));}
    if i>0 && j>0 {unique_id(b,a[0].end as int,tail,i-1,j-1);}
}
proof fn field(b:Seq<u8>,a:d::Document,c:d::Document,id:u8,x:d::Value,y:d::Value)
    requires d::document(b,a.first as int,a.entries@),d::document(b,c.first as int,c.entries@),
        d::field_value(a.entries@,id,x),d::field_value(c.entries@,id,y),
    ensures view(x)==view(y),
{
    reveal(d::document);
    if b[0]!=0xbf {
        header(b,0,5,a.entries@.len() as int,a.first as int,c.entries@.len() as int,c.first as int);
    }
    let i=choose|i:int| 0<=i<a.entries@.len() && a.entries@[i].key.id==id && a.entries@[i].value==x;
    let j=choose|j:int| 0<=j<c.entries@.len() && c.entries@[j].key.id==id && c.entries@[j].value==y;
    same(b,a.first as int,a.entries@,c.entries@,i);
    unique_id(b,c.first as int,c.entries@,i,j);
}
proof fn unique_pcr(b:Seq<u8>,first:int,a:Seq<d::Pcr>,i:int,j:int)
    requires d::pcr_prefix(b,first,a),0<=i<a.len(),0<=j<a.len(),a[i].index==a[j].index,
    ensures i==j,
    decreases a.len(),
{
    let tail=a.drop_first();
    if i==0 && j>0 {assert(tail[j-1].index==a[0].index);assert(d::has_pcr(tail,a[0].index));}
    if j==0 && i>0 {assert(tail[i-1].index==a[0].index);assert(d::has_pcr(tail,a[0].index));}
    if i>0 && j>0 {unique_pcr(b,a[0].span.end as int,tail,i-1,j-1);}
}

proof fn pcr_table(b:Seq<u8>,first:int,es:Seq<d::Entry>,i:int,p:d::PcrMap)
    requires d::prefix(b,first,es),0<=i<es.len(),es[i].value==d::Value::Pcrs(p),
    ensures d::pcr_prefix(b,p.first as int,p.entries@),
    decreases i,
{
    if i>0 {pcr_table(b,es[0].end as int,es.drop_first(),i-1,p);}
    else {reveal(d::entry);reveal(d::value);reveal(d::pcr_map);}
}
pub proof fn determinate(b:Seq<u8>,x:d::ParsedClaims,y:d::ParsedClaims)
    requires accept::parsed(b,x),accept::parsed(b,y),
    ensures x.report_data==y.report_data,x.pcrs==y.pcrs,x.timestamp==y.timestamp,
        x.certificate@==y.certificate@,
        x.cabundle@.map(|i:int,a:&[u8]| a@)==y.cabundle@.map(|i:int,a:&[u8]| a@),
{
    let (a,u)=choose|a:d::Document,u:d::Claims| d::document(b,a.first as int,a.entries@)
        && u.valid(b) && d::claims_match(a.entries@,u) && d::materialized(b,u,x);
    let (c,v)=choose|c:d::Document,v:d::Claims| d::document(b,c.first as int,c.entries@)
        && v.valid(b) && d::claims_match(c.entries@,v) && d::materialized(b,v,y);
    reveal(d::claims_match);
    field(b,a,c,6,d::Value::Bytes(u.report_data),d::Value::Bytes(v.report_data));
    field(b,a,c,4,d::Value::Bytes(u.certificate),d::Value::Bytes(v.certificate));
    field(b,a,c,1,d::Value::Uint(u.timestamp),d::Value::Uint(v.timestamp));
    let bu=choose|bu:d::Bundle| d::field_value(a.entries@,5,d::Value::Bundle(bu)) && bu.entries@==u.cabundle@;
    let bv=choose|bv:d::Bundle| d::field_value(c.entries@,5,d::Value::Bundle(bv)) && bv.entries@==v.cabundle@;
    field(b,a,c,5,d::Value::Bundle(bu),d::Value::Bundle(bv));
    assert(x.cabundle@.map(|i:int,a:&[u8]| a@) =~= y.cabundle@.map(|i:int,a:&[u8]| a@));
    let pu=choose|p:d::PcrMap| d::field_value(a.entries@,3,d::Value::Pcrs(p)) && d::pcr_claims(p,u);
    let pv=choose|p:d::PcrMap| d::field_value(c.entries@,3,d::Value::Pcrs(p)) && d::pcr_claims(p,v);
    field(b,a,c,3,d::Value::Pcrs(pu),d::Value::Pcrs(pv));
    let pi=choose|i:int| 0<=i<a.entries@.len() && a.entries@[i].key.id==3 && a.entries@[i].value==d::Value::Pcrs(pu);
    reveal(d::document);pcr_table(b,a.first as int,a.entries@,pi,pu);
    assert forall|j:int| 0<=j<3 implies #[trigger] x.pcrs@[j]==y.pcrs@[j] by {
        let i=choose|i:int| 0<=i<pu.entries@.len() && pu.entries@[i].index==j && pu.entries@[i].span==u.pcrs@[j];
        let k=choose|k:int| 0<=k<pv.entries@.len() && pv.entries@[k].index==j && pv.entries@[k].span==v.pcrs@[j];
        unique_pcr(b,pu.first as int,pu.entries@,i,k);
        assert(x.pcrs@[j]@ == y.pcrs@[j]@);
    }
    assert(x.pcrs@ =~= y.pcrs@);
}
}
