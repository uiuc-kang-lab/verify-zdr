//! Checked Nitro document grammar and original-byte claims.
use vstd::prelude::*;
use alloc::vec::Vec;
use crate::attestation_parser::MAX_DOCUMENT;

verus! {

#[derive(Clone, Copy, Debug)]
pub struct Span { pub start: usize, pub end: usize }
impl Span {
    pub open spec fn valid(self, bytes: Seq<u8>) -> bool { self.start <= self.end <= bytes.len() }
    pub open spec fn view(self, bytes: Seq<u8>) -> Seq<u8> { bytes.subrange(self.start as int, self.end as int) }
    pub fn bytes<'a>(&self, bytes: &'a [u8]) -> (out: &'a [u8])
        requires self.valid(bytes@),
        ensures out@ == self.view(bytes@),
    { &bytes[self.start..self.end] }
}

pub open spec fn be(bytes: Seq<u8>, start: int, count: nat) -> int
    decreases count,
{
    if count == 0 { 0 } else { be(bytes,start,(count-1) as nat)*256 + bytes[start+count-1] as int }
}
pub open spec fn pow256(n: nat) -> int
    decreases n,
{ if n == 0 { 1 } else { pow256((n-1) as nat)*256 } }
proof fn be_bound(bytes: Seq<u8>, start: int, n: nat)
    requires 0 <= start, start+n <= bytes.len(),
    ensures 0 <= be(bytes,start,n) < pow256(n),
    decreases n,
{
    if n > 0 { be_bound(bytes,start,(n-1) as nat); }
}
proof fn short_bound(n: nat)
    requires n <= 7,
    ensures pow256(n) <= 72057594037927936,
{
    reveal_with_fuel(pow256,8);
}

pub open spec fn header(bytes: Seq<u8>, start: int, major: int, value: int, next: int) -> bool {
    &&& 0 <= start < next <= bytes.len()
    &&& bytes[start] as int / 32 == major
    &&& 0 <= value <= u64::MAX
    &&& if bytes[start] as int % 32 < 24 {
        next == start+1 && value == bytes[start] as int % 32
    } else {
        let w=crate::attestation_parser::width(bytes[start] as int % 32);
        w>0 && next==start+1+w && value==be(bytes,start+1,w as nat)
    }
}

pub struct Head { pub value: u64, pub next: usize }
pub fn read_head(bytes: &[u8], start: usize, major: u8) -> (result: Option<Head>)
    requires start <= bytes@.len(), major <= 7,
    ensures match result { Some(h)=>header(bytes@,start as int,major as int,h.value as int,h.next as int), None=>true },
        forall|v:int,n:int| #[trigger] header(bytes@,start as int,major as int,v,n)
            ==> match result { Some(h)=>h.value==v && h.next==n, None=>false },
{
    if start==bytes.len() || bytes[start]/32 != major { return None; }
    let additional=bytes[start]%32;
    if additional<24 { return Some(Head {value:additional as u64,next:start+1}); }
    let count=if additional==24 {1usize} else if additional==25 {2usize}
        else if additional==26 {4usize} else if additional==27 {8usize} else {return None;};
    if bytes.len()-start-1<count {return None;}
    let mut value=0u64;
    let mut i=0usize;
    while i<count
        invariant i<=count<=8, start<bytes@.len()<=usize::MAX,
            start as int+1+count<=bytes@.len(),
            bytes@[start as int] as int/32==major,
            additional==bytes@[start as int] as int%32,
            count==crate::attestation_parser::width(additional as int),
            value as int==be(bytes@,start as int+1,i as nat),
        decreases count-i,
    {
        proof { be_bound(bytes@,start as int+1,i as nat); short_bound(i as nat); }
        value=value*256+bytes[start+1+i] as u64;
        i+=1;
    }
    Some(Head {value,next:start+1+count})
}

pub open spec fn string(bytes: Seq<u8>, start: int, major: int, span: Span) -> bool {
    &&& span.valid(bytes)
    &&& header(bytes,start,major,span.end as int-span.start as int,span.start as int)
}
pub fn read_string(bytes: &[u8], start: usize, major: u8) -> (result: Option<Span>)
    requires start<=bytes@.len(), major<=7,
    ensures match result {Some(s)=>string(bytes@,start as int,major as int,s),None=>true},
        forall|s:Span| #[trigger] string(bytes@,start as int,major as int,s)
            ==> match result {Some(t)=>t.start==s.start && t.end==s.end,None=>false},
{
    let h=match read_head(bytes,start,major) {Some(h)=>h,None=>return None};
    if h.value> (bytes.len()-h.next) as u64 {return None;}
    Some(Span {start:h.next,end:h.next+h.value as usize})
}

pub open spec fn continuation(b:u8)->bool {128<=b<=191}
pub open spec fn utf8_step(bytes:Seq<u8>,at:int,next:int)->bool {
    &&& 0<=at<next<=bytes.len()
    &&& (next==at+1 && bytes[at]<128)
        || (next==at+2 && 194<=bytes[at]<=223 && continuation(bytes[at+1]))
        || (next==at+3 && continuation(bytes[at+2]) &&
            ((bytes[at]==224 && 160<=bytes[at+1]<=191)
            || (bytes[at]==237 && 128<=bytes[at+1]<=159)
            || (((225<=bytes[at]<=236)||(238<=bytes[at]<=239)) && continuation(bytes[at+1]))))
        || (next==at+4 && continuation(bytes[at+2]) && continuation(bytes[at+3]) &&
            ((bytes[at]==240 && 144<=bytes[at+1]<=191)
            || (bytes[at]==244 && 128<=bytes[at+1]<=143)
            || (241<=bytes[at]<=243 && continuation(bytes[at+1]))))
}
pub open spec fn scalar_width(b:u8)->int {
    if b<128 {1} else if 194<=b<=223 {2} else if 224<=b<=239 {3}
    else if 240<=b<=244 {4} else {0}
}
pub open spec fn utf8_from(bytes:Seq<u8>,at:int)->bool
    decreases bytes.len()-at,
{
    if at==bytes.len() {true}
    else if 0<=at<bytes.len() {
        let w=scalar_width(bytes[at]);
        w>0 && at+w<=bytes.len() && utf8_step(bytes,at,at+w) && utf8_from(bytes,at+w)
    } else {false}
}
fn continuation_exec(b:u8)->(ok:bool) ensures ok==continuation(b), { b>=128 && b<=191 }
pub fn utf8(bytes:&[u8],at:usize)->(ok:bool)
    requires at<=bytes@.len(),
    ensures ok==utf8_from(bytes@,at as int),
    decreases bytes.len()-at,
{
    if at==bytes.len() {return true;}
    let b=bytes[at];
    let width=if b<128 {1usize}
    else if b>=194 && b<=223 {2usize}
    else if b>=224 && b<=239 {3usize}
    else if b>=240 && b<=244 {4usize}
    else {return false;};
    if bytes.len()-at<width {return false;}
    if width==2 && !continuation_exec(bytes[at+1]) {return false;}
    if width==3 && (!continuation_exec(bytes[at+2]) ||
        (b==224 && (bytes[at+1]<160 || bytes[at+1]>191)) ||
        (b==237 && (bytes[at+1]<128 || bytes[at+1]>159)) ||
        (b!=224 && b!=237 && !continuation_exec(bytes[at+1]))) {return false;}
    if width==4 && (!continuation_exec(bytes[at+2]) || !continuation_exec(bytes[at+3]) ||
        (b==240 && (bytes[at+1]<144 || bytes[at+1]>191)) ||
        (b==244 && (bytes[at+1]<128 || bytes[at+1]>143)) ||
        (b!=240 && b!=244 && !continuation_exec(bytes[at+1]))) {return false;}
    proof {
        assert(utf8_step(bytes@,at as int,(at+width) as int));
        assert forall|n:int| utf8_step(bytes@,at as int,n) implies n==at+width by {};
    }
    utf8(bytes,at+width)
}

pub fn equal(a:&[u8],b:&[u8])->(ok:bool)
    ensures ok==(a@==b@),
{
    if a.len()!=b.len() {return false;}
    let mut i=0usize;
    while i<a.len()
        invariant i<=a@.len(),a@.len()==b@.len(),
            forall|j:int| 0<=j<i ==> a@[j]==b@[j],
        decreases a.len()-i,
    {
        if a[i]!=b[i] {return false;}
        i+=1;
    }
    proof {assert(a@ =~= b@);}
    true
}
pub fn nonzero(bytes:&[u8])->(yes:bool)
    ensures yes==(exists|i:int| 0<=i<bytes@.len() && bytes@[i]!=0),
{
    let mut i=0usize;
    while i<bytes.len()
        invariant i<=bytes@.len(),forall|j:int| 0<=j<i ==> bytes@[j]==0,
        decreases bytes.len()-i,
    {
        if bytes[i]!=0 {return true;}
        i+=1;
    }
    false
}

pub open spec fn name(id:u8)->Seq<u8> {
    if id==0 {seq![109u8,111u8,100u8,117u8,108u8,101u8,95u8,105u8,100u8]}
    else if id==1 {seq![116u8,105u8,109u8,101u8,115u8,116u8,97u8,109u8,112u8]}
    else if id==2 {seq![100u8,105u8,103u8,101u8,115u8,116u8]}
    else if id==3 {seq![112u8,99u8,114u8,115u8]}
    else if id==4 {seq![99u8,101u8,114u8,116u8,105u8,102u8,105u8,99u8,97u8,116u8,101u8]}
    else if id==5 {seq![99u8,97u8,98u8,117u8,110u8,100u8,108u8,101u8]}
    else if id==6 {seq![117u8,115u8,101u8,114u8,95u8,100u8,97u8,116u8,97u8]}
    else if id==7 {seq![110u8,111u8,110u8,99u8,101u8]}
    else {seq![112u8,117u8,98u8,108u8,105u8,99u8,95u8,107u8,101u8,121u8]}
}
pub struct Key { pub id:u8,pub span:Span }
pub open spec fn key(bytes:Seq<u8>,at:int,k:Key)->bool {
    k.id<9 && string(bytes,at,3,k.span) && k.span.view(bytes)==name(k.id)
}
fn read_key(bytes:&[u8],at:usize)->(result:Option<Key>)
    requires at<=bytes@.len(),
    ensures match result {Some(k)=>key(bytes@,at as int,k),None=>true},
        forall|k:Key| #[trigger] key(bytes@,at as int,k) ==> match result {
            Some(r)=>r.id==k.id && r.span==k.span,None=>false},
{
    let span=match read_string(bytes,at,3) {Some(s)=>s,None=>return None};
    let raw=span.bytes(bytes);
    let id=if equal(raw,&[109u8,111u8,100u8,117u8,108u8,101u8,95u8,105u8,100u8]) {0u8}
        else if equal(raw,&[116u8,105u8,109u8,101u8,115u8,116u8,97u8,109u8,112u8]) {1u8}
        else if equal(raw,&[100u8,105u8,103u8,101u8,115u8,116u8]) {2u8}
        else if equal(raw,&[112u8,99u8,114u8,115u8]) {3u8}
        else if equal(raw,&[99u8,101u8,114u8,116u8,105u8,102u8,105u8,99u8,97u8,116u8,101u8]) {4u8}
        else if equal(raw,&[99u8,97u8,98u8,117u8,110u8,100u8,108u8,101u8]) {5u8}
        else if equal(raw,&[117u8,115u8,101u8,114u8,95u8,100u8,97u8,116u8,97u8]) {6u8}
        else if equal(raw,&[110u8,111u8,110u8,99u8,101u8]) {7u8}
        else if equal(raw,&[112u8,117u8,98u8,108u8,105u8,99u8,95u8,107u8,101u8,121u8]) {8u8}
        else {return None;};
    Some(Key {id,span})
}

pub struct Pcr { pub index:u64,pub middle:usize,pub span:Span }
#[verifier::opaque]
pub open spec fn pcr(bytes:Seq<u8>,at:int,p:Pcr)->bool {
    &&& header(bytes,at,0,p.index as int,p.middle as int)
    &&& p.index<32
    &&& string(bytes,p.middle as int,2,p.span)
    &&& p.span.end==p.span.start+48
    &&& (p.index<3 ==> exists|i:int| 0<=i<48 && p.span.view(bytes)[i]!=0)
}
fn read_pcr(bytes:&[u8],at:usize)->(result:Option<Pcr>)
    requires at<=bytes@.len(),
    ensures match result {Some(p)=>pcr(bytes@,at as int,p) && p.span.valid(bytes@) && at<p.span.end,None=>true},
        forall|p:Pcr| #[trigger] pcr(bytes@,at as int,p) ==> match result {Some(r)=>r==p,None=>false},
{
    reveal(pcr);
    let h=match read_head(bytes,at,0) {Some(h)=>h,None=>return None};
    if h.value>=32 {return None;}
    let span=match read_string(bytes,h.next,2) {Some(s)=>s,None=>return None};
    if span.end-span.start!=48 {return None;}
    if h.value<3 && !nonzero(span.bytes(bytes)) {return None;}
    Some(Pcr {index:h.value,middle:h.next,span})
}
pub open spec fn has_pcr(entries:Seq<Pcr>,index:u64)->bool {
    exists|i:int| 0<=i<entries.len() && entries[i].index==index
}
fn contains_pcr(entries:&Vec<Pcr>,index:u64)->(yes:bool)
    ensures yes==has_pcr(entries@,index),
{
    let mut i=0usize;
    while i<entries.len()
        invariant i<=entries@.len(),forall|j:int| 0<=j<i ==> entries@[j].index!=index,
        decreases entries.len()-i,
    {if entries[i].index==index {return true;} i+=1;}
    false
}
pub open spec fn pcr_prefix(bytes:Seq<u8>,first:int,entries:Seq<Pcr>)->bool
    decreases entries.len(),
{
    &&& 0<=first<=bytes.len()
    &&& if entries.len()==0 {true} else {
        pcr(bytes,first,entries[0])
        && pcr_prefix(bytes,entries[0].span.end as int,entries.drop_first())
        && !has_pcr(entries.drop_first(),entries[0].index)
    }
}
#[verifier::opaque]
pub open spec fn pcr_map(bytes:Seq<u8>,at:int,first:int,end:int,entries:Seq<Pcr>)->bool {
    &&& 3<=entries.len()<=32
    &&& header(bytes,at,5,entries.len() as int,first)
    &&& pcr_prefix(bytes,first,entries)
    &&& end==entries.last().span.end
    &&& has_pcr(entries,0) && has_pcr(entries,1) && has_pcr(entries,2)
}
pub struct PcrMap {pub first:usize,pub end:usize,pub entries:Vec<Pcr>}
fn read_pcr_sequence(bytes:&[u8],at:usize,count:usize)->(result:Option<PcrMap>)
    requires at<=bytes@.len(),count<=32,
    ensures match result {Some(m)=>m.first==at && m.entries@.len()==count
        && pcr_prefix(bytes@,at as int,m.entries@) && at<=m.end<=bytes@.len()
        && m.end==if count==0 {at} else {m.entries@.last().span.end},None=>true},
        forall|entries:Seq<Pcr>| entries.len()==count && pcr_prefix(bytes@,at as int,entries)
            ==> match result {Some(m)=>m.entries@==entries,None=>false},
    decreases count,
{
    if count==0 {return Some(PcrMap {first:at,end:at,entries:Vec::new()});}
    let p=match read_pcr(bytes,at) {Some(p)=>p,None=>return None};
    proof {
        assert forall|es:Seq<Pcr>| es.len()==count && pcr_prefix(bytes@,at as int,es)
            implies p==es[0] && es.drop_first().len()==count-1
                && pcr_prefix(bytes@,p.span.end as int,es.drop_first())
                && !has_pcr(es.drop_first(),p.index) by {
            assert(pcr(bytes@,at as int,es[0]));
        }
    }
    let tail=match read_pcr_sequence(bytes,p.span.end,count-1) {Some(t)=>t,None=>return None};
    let mut entries=tail.entries;
    if contains_pcr(&entries,p.index) {return None;}
    let ghost rest=entries@;
    entries.insert(0,p);
    proof {assert(entries@.drop_first() =~= rest);}
    Some(PcrMap {first:at,end:tail.end,entries})
}
fn read_pcr_map(bytes:&[u8],at:usize)->(result:Option<PcrMap>)
    requires at<=bytes@.len(),
    ensures match result {Some(m)=>pcr_map(bytes@,at as int,m.first as int,m.end as int,m.entries@)
        && at<m.end<=bytes@.len(),None=>true},
        forall|first:int,end:int,entries:Seq<Pcr>| #[trigger] pcr_map(bytes@,at as int,first,end,entries)
            ==> match result {Some(m)=>m.first==first && m.end==end && m.entries@==entries,None=>false},
{
    reveal(pcr_map);
    let h=match read_head(bytes,at,5) {Some(h)=>h,None=>return None};
    if h.value<3 || h.value>32 {return None;}
    let m=match read_pcr_sequence(bytes,h.next,h.value as usize) {Some(m)=>m,None=>return None};
    if !contains_pcr(&m.entries,0) || !contains_pcr(&m.entries,1) || !contains_pcr(&m.entries,2) {return None;}
    Some(m)
}

#[verifier::opaque]
pub open spec fn certificate(bytes:Seq<u8>,at:int,s:Span)->bool {
    string(bytes,at,2,s) && 0<s.end-s.start<=1024
}
fn read_certificate(bytes:&[u8],at:usize)->(result:Option<Span>)
    requires at<=bytes@.len(),
    ensures match result {Some(s)=>certificate(bytes@,at as int,s) && s.valid(bytes@) && at<s.end,None=>true},
        forall|s:Span| #[trigger] certificate(bytes@,at as int,s)
            ==> match result {Some(r)=>r==s,None=>false},
{
    reveal(certificate);
    let s=match read_string(bytes,at,2) {Some(s)=>s,None=>return None};
    if s.end-s.start==0 || s.end-s.start>1024 {return None;}
    Some(s)
}
pub open spec fn bundle_prefix(bytes:Seq<u8>,first:int,entries:Seq<Span>)->bool
    decreases entries.len(),
{
    &&& 0<=first<=bytes.len()
    &&& if entries.len()==0 {true} else {
        certificate(bytes,first,entries[0]) && bundle_prefix(bytes,entries[0].end as int,entries.drop_first())
    }
}
#[verifier::opaque]
pub open spec fn bundle(bytes:Seq<u8>,at:int,first:int,end:int,entries:Seq<Span>)->bool {
    &&& 0<entries.len()<=16
    &&& header(bytes,at,4,entries.len() as int,first)
    &&& bundle_prefix(bytes,first,entries)
    &&& end==entries.last().end
}
pub struct Bundle {pub first:usize,pub end:usize,pub entries:Vec<Span>}
fn read_bundle_sequence(bytes:&[u8],at:usize,count:usize)->(result:Option<Bundle>)
    requires at<=bytes@.len(),count<=16,
    ensures match result {Some(b)=>b.first==at && b.entries@.len()==count
        && bundle_prefix(bytes@,at as int,b.entries@) && at<=b.end<=bytes@.len()
        && b.end==if count==0 {at} else {b.entries@.last().end},None=>true},
        forall|entries:Seq<Span>| entries.len()==count && bundle_prefix(bytes@,at as int,entries)
            ==> match result {Some(b)=>b.entries@==entries,None=>false},
    decreases count,
{
    if count==0 {return Some(Bundle {first:at,end:at,entries:Vec::new()});}
    let s=match read_certificate(bytes,at) {Some(s)=>s,None=>return None};
    proof {
        assert forall|es:Seq<Span>| es.len()==count && bundle_prefix(bytes@,at as int,es)
            implies s==es[0] && es.drop_first().len()==count-1
                && bundle_prefix(bytes@,s.end as int,es.drop_first()) by {
            assert(certificate(bytes@,at as int,es[0]));
        }
    }
    let tail=match read_bundle_sequence(bytes,s.end,count-1) {Some(t)=>t,None=>return None};
    let mut entries=tail.entries;
    let ghost rest=entries@;
    entries.insert(0,s);
    proof {assert(entries@.drop_first() =~= rest);}
    Some(Bundle {first:at,end:tail.end,entries})
}
fn read_bundle(bytes:&[u8],at:usize)->(result:Option<Bundle>)
    requires at<=bytes@.len(),
    ensures match result {Some(b)=>bundle(bytes@,at as int,b.first as int,b.end as int,b.entries@)
        && at<b.end<=bytes@.len(),None=>true},
        forall|first:int,end:int,entries:Seq<Span>| #[trigger] bundle(bytes@,at as int,first,end,entries)
            ==> match result {Some(b)=>b.first==first && b.end==end && b.entries@==entries,None=>false},
{
    reveal(bundle);
    let h=match read_head(bytes,at,4) {Some(h)=>h,None=>return None};
    if h.value==0 || h.value>16 {return None;}
    read_bundle_sequence(bytes,h.next,h.value as usize)
}

pub enum Value {Text(Span),Uint(u64),Pcrs(PcrMap),Bytes(Span),Bundle(Bundle),Null}
#[verifier::opaque]
pub open spec fn value(bytes:Seq<u8>,id:u8,at:int,end:int,v:Value)->bool {
    &&& 0<=at<end<=bytes.len()
    &&& match v {
        Value::Text(s)=>string(bytes,at,3,s) && end==s.end &&
            ((id==0 && 0<s.end-s.start<=256 && utf8_from(s.view(bytes),0))
            || (id==2 && s.view(bytes)==seq![83u8,72u8,65u8,51u8,56u8,52u8])),
        Value::Uint(n)=>id==1 && n>0 && header(bytes,at,0,n as int,end),
        Value::Pcrs(p)=>id==3 && pcr_map(bytes,at,p.first as int,end,p.entries@) && end==p.end,
        Value::Bytes(s)=>end==s.end && ((id==4 && certificate(bytes,at,s))
            || (id==6 && string(bytes,at,2,s) && s.end-s.start==32)),
        Value::Bundle(b)=>id==5 && bundle(bytes,at,b.first as int,end,b.entries@) && end==b.end,
        Value::Null=>(id==7 || id==8) && end==at+1 && bytes[at]==246,
    }
}
pub struct ParsedValue {pub end:usize,pub value:Value}
#[verifier::rlimit(20)]
fn read_value(bytes:&[u8],at:usize,id:u8)->(result:Option<ParsedValue>)
    requires at<=bytes@.len(),id<9,
    ensures match result {Some(v)=>value(bytes@,id,at as int,v.end as int,v.value) && at<v.end<=bytes@.len(),None=>true},
        forall|end:int,v:Value| #[trigger] value(bytes@,id,at as int,end,v)
            ==> match result {Some(r)=>r.end==end,None=>false},
{
    reveal(value);
    if id==0 || id==2 {
        let s=match read_string(bytes,at,3) {Some(s)=>s,None=>return None};
        if id==0 && (s.end-s.start==0 || s.end-s.start>256 || !utf8(s.bytes(bytes),0)) {return None;}
        if id==2 && !equal(s.bytes(bytes),&[83u8,72u8,65u8,51u8,56u8,52u8]) {return None;}
        return Some(ParsedValue {end:s.end,value:Value::Text(s)});
    }
    if id==1 {
        let h=match read_head(bytes,at,0) {Some(h)=>h,None=>return None};
        if h.value==0 {return None;}
        return Some(ParsedValue {end:h.next,value:Value::Uint(h.value)});
    }
    if id==3 {
        let p=match read_pcr_map(bytes,at) {Some(p)=>p,None=>return None};
        return Some(ParsedValue {end:p.end,value:Value::Pcrs(p)});
    }
    if id==4 {
        let s=match read_certificate(bytes,at) {Some(s)=>s,None=>return None};
        return Some(ParsedValue {end:s.end,value:Value::Bytes(s)});
    }
    if id==5 {
        let b=match read_bundle(bytes,at) {Some(b)=>b,None=>return None};
        return Some(ParsedValue {end:b.end,value:Value::Bundle(b)});
    }
    if id==6 {
        let s=match read_string(bytes,at,2) {Some(s)=>s,None=>return None};
        if s.end-s.start!=32 {return None;}
        return Some(ParsedValue {end:s.end,value:Value::Bytes(s)});
    }
    if at==bytes.len() || bytes[at]!=246 {return None;}
    Some(ParsedValue {end:at+1,value:Value::Null})
}

pub struct Entry {pub key:Key,pub end:usize,pub value:Value}
#[verifier::opaque]
pub open spec fn entry(bytes:Seq<u8>,at:int,e:Entry)->bool {
    key(bytes,at,e.key) && value(bytes,e.key.id,e.key.span.end as int,e.end as int,e.value)
}
fn read_entry(bytes:&[u8],at:usize)->(result:Option<Entry>)
    requires at<=bytes@.len(),
    ensures match result {Some(e)=>entry(bytes@,at as int,e) && at<e.end<=bytes@.len(),None=>true},
        forall|e:Entry| #[trigger] entry(bytes@,at as int,e)
            ==> match result {Some(r)=>r.key==e.key && r.end==e.end,None=>false},
{
    reveal(entry);
    let k=match read_key(bytes,at) {Some(k)=>k,None=>return None};
    let v=match read_value(bytes,k.span.end,k.id) {Some(v)=>v,None=>return None};
    Some(Entry {key:k,end:v.end,value:v.value})
}
pub open spec fn has_field(entries:Seq<Entry>,id:u8)->bool {
    exists|i:int| 0<=i<entries.len() && entries[i].key.id==id
}
fn contains(entries:&Vec<Entry>,id:u8)->(yes:bool)
    ensures yes==has_field(entries@,id),
{
    let mut i=0usize;
    while i<entries.len()
        invariant i<=entries@.len(),forall|j:int| 0<=j<i ==> entries@[j].key.id!=id,
        decreases entries.len()-i,
    {if entries[i].key.id==id {return true;} i+=1;}
    false
}
pub open spec fn prefix(bytes:Seq<u8>,first:int,entries:Seq<Entry>)->bool
    decreases entries.len(),
{
    &&& 0<=first<=bytes.len()
    &&& if entries.len()==0 {true} else {
        entry(bytes,first,entries[0])
        && prefix(bytes,entries[0].end as int,entries.drop_first())
        && !has_field(entries.drop_first(),entries[0].key.id)
    }
}
pub open spec fn same_entries(a:Seq<Entry>,b:Seq<Entry>)->bool {
    a.len()==b.len() && forall|i:int| 0<=i<a.len() ==> a[i].key==b[i].key && a[i].end==b[i].end
}
proof fn same_has(a:Seq<Entry>,b:Seq<Entry>,id:u8)
    requires same_entries(a,b),
    ensures has_field(a,id)==has_field(b,id),
{}
pub struct Entries {pub end:usize,pub entries:Vec<Entry>}
#[verifier::rlimit(20)]
fn read_entries(bytes:&[u8],at:usize,count:usize)->(result:Option<Entries>)
    requires at<=bytes@.len(),count<=9,
    ensures match result {Some(m)=>m.entries@.len()==count
        && prefix(bytes@,at as int,m.entries@) && at<=m.end<=bytes@.len()
        && m.end==if count==0 {at} else {m.entries@.last().end},None=>true},
        forall|es:Seq<Entry>| es.len()==count && prefix(bytes@,at as int,es)
            ==> match result {Some(m)=>same_entries(m.entries@,es),None=>false},
    decreases count,
{
    if count==0 {return Some(Entries {end:at,entries:Vec::new()});}
    let e=match read_entry(bytes,at) {Some(e)=>e,None=>return None};
    proof {
        assert forall|es:Seq<Entry>| es.len()==count && prefix(bytes@,at as int,es)
            implies e.key==es[0].key && e.end==es[0].end && es.drop_first().len()==count-1
                && prefix(bytes@,e.end as int,es.drop_first())
                && !has_field(es.drop_first(),e.key.id) by {
            assert(entry(bytes@,at as int,es[0]));
        }
    }
    let tail=match read_entries(bytes,e.end,count-1) {Some(t)=>t,None=>return None};
    let mut entries=tail.entries;
    proof {
        assert forall|es:Seq<Entry>| es.len()==count && prefix(bytes@,at as int,es)
            implies same_entries(entries@,es.drop_first()) && !has_field(entries@,e.key.id) by {
            same_has(entries@,es.drop_first(),e.key.id);
        }
    }
    if contains(&entries,e.key.id) {return None;}
    let ghost rest=entries@;
    entries.insert(0,e);
    proof {
        assert(entries@.drop_first() =~= rest);
        assert forall|es:Seq<Entry>| es.len()==count && prefix(bytes@,at as int,es)
            implies same_entries(entries@,es) by {
            assert forall|i:int| 0<=i<entries@.len() implies entries@[i].key==es[i].key && entries@[i].end==es[i].end by {
                if i>0 {assert(rest[i-1].key==es.drop_first()[i-1].key);}
            }
        }
    }
    Some(Entries {end:tail.end,entries})
}
/// Nitro can emit the complete nine-field document in a break-terminated
/// map. Only the outer map has this alternative encoding. All field values
/// and the COSE signature input are still read from the original bytes.
pub open spec fn document_frame(bytes:Seq<u8>,count:int,first:int,end:int)->bool {
    &&& 0<bytes.len()
    &&& if bytes[0]==0xbf {
        count==9 && first==1 && end==bytes.len()-1 && bytes.last()==0xff
    } else {
        header(bytes,0,5,count,first) && end==bytes.len()
    }
}
#[verifier::opaque]
pub open spec fn document(bytes:Seq<u8>,first:int,entries:Seq<Entry>)->bool {
    &&& 0<bytes.len()<=MAX_DOCUMENT
    &&& 7<=entries.len()<=9
    &&& document_frame(bytes,entries.len() as int,first,entries.last().end as int)
    &&& prefix(bytes,first,entries)
    &&& forall|id:u8| id<7 ==> has_field(entries,id)
}
pub struct Document {pub first:usize,pub entries:Vec<Entry>}
#[verifier::rlimit(20)]
pub fn decode(bytes:&[u8])->(result:Option<Document>)
    ensures match result {Some(d)=>document(bytes@,d.first as int,d.entries@),None=>true},
        (exists|first:int,es:Seq<Entry>| document(bytes@,first,es)) ==> result is Some,
{
    reveal(document);
    if bytes.len()==0 || bytes.len()>MAX_DOCUMENT {return None;}
    let (first,count,end)=if bytes[0]==0xbf {
        if bytes[bytes.len()-1]!=0xff {return None;}
        (1,9,bytes.len()-1)
    } else {
        let h=match read_head(bytes,0,5) {Some(h)=>h,None=>return None};
        if h.value<7 || h.value>9 {return None;}
        (h.next,h.value as usize,bytes.len())
    };
    let m=match read_entries(bytes,first,count) {Some(m)=>m,None=>return None};
    let entries=m.entries;
    if m.end!=end {return None;}
    proof {
        assert forall|first:int,es:Seq<Entry>| document(bytes@,first,es)
            implies same_entries(entries@,es) by {};
    }
    let mut id=0u8;
    while id<7
        invariant id<=7,7<=entries@.len()<=9,0<bytes@.len()<=MAX_DOCUMENT,
            document_frame(bytes@,entries@.len() as int,first as int,entries@.last().end as int),
            prefix(bytes@,first as int,entries@),forall|j:u8| j<id ==> has_field(entries@,j),
            forall|first:int,es:Seq<Entry>| document(bytes@,first,es) ==> same_entries(entries@,es),
        decreases 7-id,
    {
        proof {
            assert forall|first:int,es:Seq<Entry>| document(bytes@,first,es) implies has_field(entries@,id) by {
                reveal(document);
                assert(has_field(es,id));
                same_has(entries@,es,id);
            }
        }
        if !contains(&entries,id) {return None;}
        id+=1;
    }
    Some(Document {first,entries})
}

proof fn prefix_member(bytes:Seq<u8>,first:int,es:Seq<Entry>,i:int)
    requires prefix(bytes,first,es),0<=i<es.len(),
    ensures entry(bytes,if i==0 {first} else {es[i-1].end as int},es[i]),
    decreases i,
{
    if i>0 {prefix_member(bytes,es[0].end as int,es.drop_first(),i-1);}
}
fn find_entry(_bytes:&[u8],d:&Document,id:u8)->(result:Option<usize>)
    requires document(_bytes@,d.first as int,d.entries@),id<7,
    ensures result is Some,
        match result {Some(i)=>i<d.entries@.len() && d.entries@[i as int].key.id==id
            && value(_bytes@,id,d.entries@[i as int].key.span.end as int,d.entries@[i as int].end as int,d.entries@[i as int].value),None=>false},
{
    reveal(document);
    let mut i=0usize;
    while i<d.entries.len()
        invariant i<=d.entries@.len(),has_field(d.entries@,id),prefix(_bytes@,d.first as int,d.entries@),
            forall|j:int| 0<=j<i ==> d.entries@[j].key.id!=id,
        decreases d.entries.len()-i,
    {
        if d.entries[i].key.id==id {
            proof {prefix_member(_bytes@,d.first as int,d.entries@,i as int);reveal(entry);}
            return Some(i);
        }
        i+=1;
    }
    None
}
proof fn pcr_member(bytes:Seq<u8>,first:int,es:Seq<Pcr>,i:int)
    requires pcr_prefix(bytes,first,es),0<=i<es.len(),
    ensures pcr(bytes,if i==0 {first} else {es[i-1].span.end as int},es[i]),
    decreases i,
{
    if i>0 {pcr_member(bytes,es[0].span.end as int,es.drop_first(),i-1);}
}
fn find_pcr(_bytes:&[u8],p:&PcrMap,index:u64)->(result:Option<Span>)
    requires exists|at:int| pcr_map(_bytes@,at,p.first as int,p.end as int,p.entries@),index<3,
    ensures result is Some,
        match result {Some(s)=>s.valid(_bytes@) && s.end-s.start==48
            && exists|i:int| 0<=i<p.entries@.len() && p.entries@[i].index==index && p.entries@[i].span==s,None=>false},
{
    reveal(pcr_map);
    let mut i=0usize;
    while i<p.entries.len()
        invariant i<=p.entries@.len(),has_pcr(p.entries@,index),pcr_prefix(_bytes@,p.first as int,p.entries@),
            forall|j:int| 0<=j<i ==> p.entries@[j].index!=index,
        decreases p.entries.len()-i,
    {
        if p.entries[i].index==index {
            proof {pcr_member(_bytes@,p.first as int,p.entries@,i as int);reveal(pcr);}
            return Some(p.entries[i].span);
        }
        i+=1;
    }
    None
}
proof fn bundle_member(bytes:Seq<u8>,first:int,es:Seq<Span>,i:int)
    requires bundle_prefix(bytes,first,es),0<=i<es.len(),
    ensures certificate(bytes,if i==0 {first} else {es[i-1].end as int},es[i]),
    decreases i,
{
    if i>0 {bundle_member(bytes,es[0].end as int,es.drop_first(),i-1);}
}
pub struct Claims {
    pub timestamp:u64,
    pub certificate:Span,
    pub cabundle:Vec<Span>,
    pub pcrs:[Span;3],
    pub report_data:Span,
}
impl Claims {
    pub open spec fn valid(&self,bytes:Seq<u8>)->bool {
        &&& self.timestamp>0
        &&& self.certificate.valid(bytes) && 0<self.certificate.end-self.certificate.start<=1024
        &&& 0<self.cabundle@.len()<=16
        &&& forall|i:int| 0<=i<self.cabundle@.len() ==> self.cabundle@[i].valid(bytes)
            && 0<self.cabundle@[i].end-self.cabundle@[i].start<=1024
        &&& forall|i:int| 0<=i<3 ==> self.pcrs@[i].valid(bytes) && self.pcrs@[i].end-self.pcrs@[i].start==48
        &&& self.report_data.valid(bytes) && self.report_data.end-self.report_data.start==32
    }
}
pub open spec fn field_value(es:Seq<Entry>,id:u8,v:Value)->bool {
    exists|i:int| 0<=i<es.len() && es[i].key.id==id && es[i].value==v
}
pub open spec fn pcr_claims(p:PcrMap,c:Claims)->bool {
    forall|j:int| 0<=j<3 ==> exists|i:int| 0<=i<p.entries@.len()
        && p.entries@[i].index==j && p.entries@[i].span==#[trigger] c.pcrs@[j]
}
#[verifier::opaque]
pub open spec fn claims_match(es:Seq<Entry>,c:Claims)->bool {
    &&& field_value(es,1,Value::Uint(c.timestamp))
    &&& field_value(es,4,Value::Bytes(c.certificate))
    &&& field_value(es,6,Value::Bytes(c.report_data))
    &&& exists|b:Bundle| field_value(es,5,Value::Bundle(b)) && b.entries@==c.cabundle@
    &&& exists|p:PcrMap| field_value(es,3,Value::Pcrs(p)) && pcr_claims(p,c)
}
#[verifier::rlimit(20)]
pub fn claims(bytes:&[u8],d:&Document)->(result:Option<Claims>)
    requires document(bytes@,d.first as int,d.entries@),
    ensures result is Some,
        match result {Some(c)=>c.valid(bytes@) && claims_match(d.entries@,c),None=>false},
{
    reveal(value);reveal(certificate);reveal(bundle);
    let ti=match find_entry(bytes,d,1) {Some(i)=>i,None=>return None};
    let timestamp=match &d.entries[ti].value {Value::Uint(n)=>*n,_=>return None};
    let ci=match find_entry(bytes,d,4) {Some(i)=>i,None=>return None};
    let cert_span=match &d.entries[ci].value {Value::Bytes(s)=>*s,_=>return None};
    let ui=match find_entry(bytes,d,6) {Some(i)=>i,None=>return None};
    let report_data=match &d.entries[ui].value {Value::Bytes(s)=>*s,_=>return None};
    let bi=match find_entry(bytes,d,5) {Some(i)=>i,None=>return None};
    let bundle=match &d.entries[bi].value {Value::Bundle(b)=>b,_=>return None};
    let mut cabundle=Vec::<Span>::new();
    let mut i=0usize;
    while i<bundle.entries.len()
        invariant i<=bundle.entries@.len()<=16,0<bundle.entries@.len(),
            bundle_prefix(bytes@,bundle.first as int,bundle.entries@),
            cabundle@==bundle.entries@.take(i as int),
            forall|j:int| 0<=j<cabundle@.len() ==> cabundle@[j].valid(bytes@)
                && 0<cabundle@[j].end-cabundle@[j].start<=1024,
        decreases bundle.entries.len()-i,
    {
        proof {bundle_member(bytes@,bundle.first as int,bundle.entries@,i as int);reveal(certificate);}
        cabundle.push(bundle.entries[i]);
        i+=1;
    }
    let pi=match find_entry(bytes,d,3) {Some(i)=>i,None=>return None};
    let p=match &d.entries[pi].value {Value::Pcrs(p)=>p,_=>return None};
    let p0=match find_pcr(bytes,p,0) {Some(s)=>s,None=>return None};
    let p1=match find_pcr(bytes,p,1) {Some(s)=>s,None=>return None};
    let p2=match find_pcr(bytes,p,2) {Some(s)=>s,None=>return None};
    let c=Claims {timestamp,certificate:cert_span,cabundle,pcrs:[p0,p1,p2],report_data};
    proof {
        reveal(claims_match);
        assert(field_value(d.entries@,1,Value::Uint(timestamp)));
        assert(field_value(d.entries@,4,Value::Bytes(cert_span)));
        assert(field_value(d.entries@,6,Value::Bytes(report_data)));
        assert(field_value(d.entries@,5,Value::Bundle(*bundle)));
        assert(c.cabundle@==bundle.entries@);
        assert(exists|b:Bundle| field_value(d.entries@,5,Value::Bundle(b)) && b.entries@==c.cabundle@);
        assert(field_value(d.entries@,3,Value::Pcrs(*p)));
        assert forall|j:int| 0<=j<3 implies exists|i:int| 0<=i<p.entries@.len()
            && p.entries@[i].index==j && p.entries@[i].span==#[trigger] c.pcrs@[j] by {
            if j==0 {} else if j==1 {} else {}
        }
    }
    proof {
        assert(c.valid(bytes@));reveal(claims_match);
        assert(pcr_claims(*p,c));
        assert(exists|m:PcrMap| field_value(d.entries@,3,Value::Pcrs(m)) && pcr_claims(m,c));
        assert(claims_match(d.entries@,c));
    }
    Some(c)
}

pub fn copy_array<const N:usize>(bytes:&[u8])->(result:[u8;N])
    requires bytes@.len()==N,
    ensures result@==bytes@,
{
    let mut out=[0u8;N];
    let mut i=0usize;
    while i<N
        invariant i<=N,out@.len()==N,bytes@.len()==N,
            forall|j:int| 0<=j<i ==> out@[j]==bytes@[j],
        decreases N-i,
    {out[i]=bytes[i];i+=1;}
    proof {assert(out@ =~= bytes@);}
    out
}
pub fn pcr_arrays(bytes:&[u8],c:&Claims)->(result:[[u8;48];3])
    requires c.valid(bytes@),
    ensures forall|j:int| 0<=j<3 ==> result@[j]@==c.pcrs@[j].view(bytes@),
{
    [copy_array::<48>(c.pcrs[0].bytes(bytes)),copy_array::<48>(c.pcrs[1].bytes(bytes)),copy_array::<48>(c.pcrs[2].bytes(bytes))]
}
pub fn report_data(bytes:&[u8],c:&Claims)->(result:[u8;32])
    requires c.valid(bytes@),
    ensures result@==c.report_data.view(bytes@),
{copy_array::<32>(c.report_data.bytes(bytes))}

pub struct ParsedClaims<'a> {
    pub timestamp:u64,
    pub certificate:&'a [u8],
    pub cabundle:Vec<&'a [u8]>,
    pub pcrs:[[u8;48];3],
    pub report_data:[u8;32],
}
pub open spec fn materialized(bytes:Seq<u8>,c:Claims,v:ParsedClaims)->bool {
    &&& v.timestamp==c.timestamp
    &&& v.certificate@==c.certificate.view(bytes)
    &&& v.cabundle@.len()==c.cabundle@.len()
    &&& forall|i:int| 0<=i<v.cabundle@.len() ==> v.cabundle@[i]@==c.cabundle@[i].view(bytes)
    &&& forall|i:int| 0<=i<3 ==> v.pcrs@[i]@==c.pcrs@[i].view(bytes)
    &&& v.report_data@==c.report_data.view(bytes)
}
fn materialize<'a>(bytes:&'a [u8],c:&Claims)->(out:ParsedClaims<'a>)
    requires c.valid(bytes@),
    ensures materialized(bytes@,*c,out),
{
    let certificate=c.certificate.bytes(bytes);
    let pcrs=pcr_arrays(bytes,c);
    let report_data=report_data(bytes,c);
    let mut cabundle=Vec::<&[u8]>::new();
    let mut i=0usize;
    while i<c.cabundle.len()
        invariant c.valid(bytes@),i<=c.cabundle@.len(),cabundle@.len()==i,
            forall|j:int| 0<=j<i ==> cabundle@[j]@==c.cabundle@[j].view(bytes@),
        decreases c.cabundle.len()-i,
    {
        cabundle.push(c.cabundle[i].bytes(bytes));
        i+=1;
    }
    ParsedClaims {timestamp:c.timestamp,certificate,cabundle,pcrs,report_data}
}
/// Production entry point: parse, validate, extract and copy are all checked.
#[verifier::rlimit(20)]
pub fn parse(bytes:&[u8])->(result:Option<ParsedClaims<'_>>)
    ensures match result {Some(v)=>exists|d:Document,c:Claims|
        document(bytes@,d.first as int,d.entries@) && c.valid(bytes@)
        && claims_match(d.entries@,c) && materialized(bytes@,c,v),None=>true},
        (exists|first:int,es:Seq<Entry>| document(bytes@,first,es)) ==> result is Some,
{
    let d=match decode(bytes) {Some(d)=>d,None=>return None};
    let c=match claims(bytes,&d) {Some(c)=>c,None=>return None};
    let out=materialize(bytes,&c);
    Some(out)
}

pub open spec fn byte_header(n:int)->Seq<u8> {
    if n<24 {seq![(64+n) as u8]}
    else if n<256 {seq![88u8,n as u8]}
    else {seq![89u8,(n/256) as u8,(n%256) as u8]}
}
pub open spec fn signing_bytes(protected:Seq<u8>,payload:Seq<u8>)->Seq<u8> {
    seq![132u8,106u8,83u8,105u8,103u8,110u8,97u8,116u8,117u8,114u8,101u8,49u8]
        + byte_header(protected.len() as int) + protected + seq![64u8]
        + byte_header(payload.len() as int) + payload
}
fn append(out:&mut Vec<u8>,bytes:&[u8])
    requires old(out)@.len()+bytes@.len()<=usize::MAX,
    ensures final(out)@==old(out)@+bytes@,
{
    let ghost initial=out@;
    let mut i=0usize;
    while i<bytes.len()
        invariant i<=bytes@.len(),initial.len()+bytes@.len()<=usize::MAX,
            out@==initial+bytes@.take(i as int),
        decreases bytes.len()-i,
    {out.push(bytes[i]);i+=1;}
}
fn append_byte_header(out:&mut Vec<u8>,n:usize)
    requires n<=MAX_DOCUMENT,old(out)@.len()<=usize::MAX-3,
    ensures final(out)@==old(out)@+byte_header(n as int),
{
    if n<24 {out.push(64+n as u8);}
    else if n<256 {out.push(88);out.push(n as u8);}
    else {out.push(89);out.push((n/256) as u8);out.push((n%256) as u8);}
}
/// Canonical COSE Sig_structure, retaining the original protected/payload bytes.
pub fn signature_structure(protected:&[u8],payload:&[u8])->(result:Option<Vec<u8>>)
    ensures match result {Some(v)=>v@==signing_bytes(protected@,payload@)
        && v@.len()<=MAX_DOCUMENT+21,None=>true},
        (result is Some)==(protected@.len()==4 && payload@.len()<=MAX_DOCUMENT),
{
    if protected.len()!=4 || payload.len()>MAX_DOCUMENT {return None;}
    let mut out=Vec::<u8>::new();
    append(&mut out,&[132u8,106u8,83u8,105u8,103u8,110u8,97u8,116u8,117u8,114u8,101u8,49u8]);
    append_byte_header(&mut out,protected.len());
    append(&mut out,protected);
    out.push(64);
    append_byte_header(&mut out,payload.len());
    append(&mut out,payload);
    Some(out)
}

}
