//! Restricted Nitro certificate path validation over exact signed DER spans.
//! The supported profile is explicit. Unsupported extensions/constraints fail
//! closed. Only SHA-384 and mathematical P-384 signature verification are
//! primitive contracts; path construction and policy are checked here.
use vstd::prelude::*;
use alloc::vec::Vec;
use crate::attestation_der as der;
use crate::attestation_document::equal;

verus! {
#[derive(Clone,Copy,Debug)]
pub struct Date {pub year:u64,pub month:u64,pub day:u64,pub hour:u64,pub minute:u64,pub second:u64}
pub open spec fn leap(y:int)->bool {y%4==0 && (y%100!=0 || y%400==0)}
pub open spec fn month_days(y:int,m:int)->int {
    if m==2 {if leap(y) {29} else {28}}
    else if m==4 || m==6 || m==9 || m==11 {30} else {31}
}
pub open spec fn before_month(m:int)->int {
    if m==1 {0} else if m==2 {31} else if m==3 {59} else if m==4 {90}
    else if m==5 {120} else if m==6 {151} else if m==7 {181} else if m==8 {212}
    else if m==9 {243} else if m==10 {273} else if m==11 {304} else {334}
}
pub open spec fn date_valid(d:Date)->bool {
    1970<=d.year<=9999 && 1<=d.month<=12 && 1<=d.day<=month_days(d.year as int,d.month as int)
        && d.hour<24 && d.minute<60 && d.second<60
}
pub open spec fn epoch(d:Date)->int {
    let y=d.year as int-1;
    (365*(d.year as int-1970)+y/4-y/100+y/400-477
        +before_month(d.month as int)+(if d.month>2 && leap(d.year as int) {1int} else {0int})+d.day-1)*86400
        +d.hour*3600+d.minute*60+d.second
}
pub open spec fn decimal(bytes:Seq<u8>,at:int,n:nat)->int
    decreases n,
{if n==0 {0} else {10*decimal(bytes,at,(n-1) as nat)+(bytes[at+n-1] as int-48)}}
pub open spec fn digits(bytes:Seq<u8>,at:int,n:nat)->bool {
    0<=at && at+n<=bytes.len() && forall|i:int| 0<=i<n ==> 48<=#[trigger] bytes[at+i]<=57
}
fn number(bytes:&[u8],at:usize,n:usize)->(result:Option<u64>)
    requires at<=bytes@.len(),n<=4,
    ensures match result {Some(v)=>digits(bytes@,at as int,n as nat) && v==decimal(bytes@,at as int,n as nat) && v<10000,None=>true},
        digits(bytes@,at as int,n as nat) ==> result is Some,
{
    if bytes.len()-at<n {return None;}
    let mut v=0u64;let mut i=0usize;
    while i<n
        invariant i<=n<=4,at+n<=bytes@.len(),v==decimal(bytes@,at as int,i as nat),
            v< if i==0 {1int} else if i==1 {10} else if i==2 {100} else if i==3 {1000} else {10000},
            forall|j:int| 0<=j<i ==> 48<=#[trigger] bytes@[at+j]<=57,
        decreases n-i,
    {
        let b=bytes[at+i];if b<48 || b>57 {return None;}
        v=v*10+(b-48) as u64;i+=1;
    }
    Some(v)
}
pub open spec fn date_encoding(bytes:Seq<u8>,t:der::Tlv,d:Date)->bool {
    &&& t.valid(bytes) && date_valid(d)
    &&& ((der::tlv(bytes,t.start as int,23,t) && t.end-t.content==13
        && digits(bytes,t.content as int,2)
        && d.year==(if decimal(bytes,t.content as int,2)>=50 {1900int} else {2000int})+decimal(bytes,t.content as int,2))
        || (der::tlv(bytes,t.start as int,24,t) && t.end-t.content==15
            && digits(bytes,t.content as int,4) && d.year==decimal(bytes,t.content as int,4) && d.year>=2050))
    &&& digits(bytes,t.end as int-11,10)
    &&& d.month==decimal(bytes,t.end as int-11,2) && d.day==decimal(bytes,t.end as int-9,2)
    &&& d.hour==decimal(bytes,t.end as int-7,2) && d.minute==decimal(bytes,t.end as int-5,2)
    &&& d.second==decimal(bytes,t.end as int-3,2) && bytes[t.end as int-1]==90
}
fn to_seconds(d:Date)->(out:u64)
    requires date_valid(d),
    ensures out==epoch(d),out<=253402300799,
{
    let y=d.year-1;
    let leap_days=y/4-y/100+y/400;
    let days=365*(d.year-1970)+leap_days-477;
    let month=if d.month==1 {0u64} else if d.month==2 {31} else if d.month==3 {59}
        else if d.month==4 {90} else if d.month==5 {120} else if d.month==6 {151}
        else if d.month==7 {181} else if d.month==8 {212} else if d.month==9 {243}
        else if d.month==10 {273} else if d.month==11 {304} else {334};
    let leap=if d.month>2 && d.year%4==0 && (d.year%100!=0 || d.year%400==0) {1u64} else {0};
    (days+month+leap+d.day-1)*86400+d.hour*3600+d.minute*60+d.second
}
#[derive(Clone,Copy,Debug)]
pub struct Time {pub span:der::Tlv,pub seconds:u64}
fn time(bytes:&[u8],at:usize)->(result:Option<Time>)
    requires at<=bytes@.len(),
    ensures match result {Some(t)=>t.span.start==at && exists|d:Date| date_encoding(bytes@,t.span,d) && t.seconds==epoch(d),None=>true},
{
    if at==bytes.len() {return None;}
    let tag=bytes[at];if tag!=23 && tag!=24 {return None;}
    let t=match der::read(bytes,at,tag) {Some(t)=>t,None=>return None};
    let width=if tag==23 {2usize} else {4usize};
    if t.end-t.content!=width+11 || bytes[t.end-1]!=90 {return None;}
    let short=match number(bytes,t.content,width) {Some(n)=>n,None=>return None};
    let year=if tag==23 {if short>=50 {short+1900} else {short+2000}} else {short};
    if year<1970 || year>9999 || (tag==24 && year<2050) {return None;}
    let month=match number(bytes,t.end-11,2) {Some(n)=>n,None=>return None};
    let day=match number(bytes,t.end-9,2) {Some(n)=>n,None=>return None};
    let hour=match number(bytes,t.end-7,2) {Some(n)=>n,None=>return None};
    let minute=match number(bytes,t.end-5,2) {Some(n)=>n,None=>return None};
    let second=match number(bytes,t.end-3,2) {Some(n)=>n,None=>return None};
    let days=if month==2 {if year%4==0 && (year%100!=0 || year%400==0) {29u64} else {28}}
        else if month==4 || month==6 || month==9 || month==11 {30} else {31};
    if month<1 || month>12 || day<1 || day>days || hour>=24 || minute>=60 || second>=60 {return None;}
    let d=Date{year,month,day,hour,minute,second};
    proof {
        assert forall|i:int| 0<=i<10 implies 48<=#[trigger] bytes@[t.end as int-11+i]<=57 by {
            if i<2 {assert(48<=bytes@[t.end as int-11+i]<=57);}
            else if i<4 {assert(48<=bytes@[t.end as int-9+(i-2)]<=57);}
            else if i<6 {assert(48<=bytes@[t.end as int-7+(i-4)]<=57);}
            else if i<8 {assert(48<=bytes@[t.end as int-5+(i-6)]<=57);}
            else {assert(48<=bytes@[t.end as int-3+(i-8)]<=57);}
        }
        assert(date_encoding(bytes@,t,d));
    }
    Some(Time{span:t,seconds:to_seconds(d)})
}
pub open spec fn validity(bytes:Seq<u8>,v:der::Tlv,start:u64,end:u64)->bool {
    exists|a:der::Tlv,b:der::Tlv,da:Date,db:Date|
        a.start==v.content && date_encoding(bytes,a,da)
        && b.start==a.end && date_encoding(bytes,b,db) && b.end==v.end
        && start==epoch(da) && end==epoch(db) && start<=end
}
pub fn validity_period(bytes:&[u8],v:&der::Tlv)->(result:Option<(u64,u64)>)
    requires v.valid(bytes@),
    ensures match result {Some((start,end))=>validity(bytes@,*v,start,end),None=>true},
{
    let a=match time(bytes,v.content) {Some(t)=>t,None=>return None};
    let b=match time(bytes,a.span.end) {Some(t)=>t,None=>return None};
    if b.span.end!=v.end || a.seconds>b.seconds {return None;}
    Some((a.seconds,b.seconds))
}#[derive(Clone,Copy,Debug)]
pub struct Basic {pub ca:bool,pub maximum:u8}
pub open spec fn basic(bytes:Seq<u8>,v:der::Tlv,b:Basic)->bool {
    exists|s:der::Tlv| der::tlv(bytes,v.content as int,48,s) && s.end==v.end
        && ((!b.ca && s.content==s.end && b.maximum==0)
            || (b.ca && s.content+3<=s.end
                && bytes.subrange(s.content as int,s.content as int+3)==seq![1u8,1u8,255u8]
                && ((s.content+3==s.end && b.maximum==16)
                    || (s.content+6==s.end && bytes[s.content as int+3]==2
                        && bytes[s.content as int+4]==1 && bytes[s.content as int+5]<=16
                        && b.maximum==bytes[s.content as int+5]))))
}
fn basic_constraints(bytes:&[u8],v:&der::Tlv)->(out:Option<Basic>)
    requires v.valid(bytes@),
    ensures match out {Some(b)=>basic(bytes@,*v,b),None=>true},
{
    let s=match der::read(bytes,v.content,48) {Some(s)=>s,None=>return None};
    if s.end!=v.end {return None;}
    if s.content==s.end {return Some(Basic{ca:false,maximum:0});}
    if s.end-s.content<3 || !equal(&bytes[s.content..s.content+3],&[1,1,255]) {return None;}
    if s.content+3==s.end {return Some(Basic{ca:true,maximum:16});}
    if s.end-s.content!=6 || bytes[s.content+3]!=2 || bytes[s.content+4]!=1 || bytes[s.content+5]>16 {return None;}
    Some(Basic{ca:true,maximum:bytes[s.content+5]})
}
pub open spec fn usage_bits(bytes:Seq<u8>,v:der::Tlv,bits:u16)->bool {
    exists|b:der::Tlv| der::tlv(bytes,v.content as int,3,b) && b.end==v.end
        && ((b.end-b.content==2 && bytes[b.content as int]<=7
            && bytes[b.content as int+1] as int % (2*der::bit(bytes[b.content as int]))==der::bit(bytes[b.content as int])
            && bits==bytes[b.content as int+1])
            || (b.end-b.content==3 && bytes[b.content as int]==7 && bytes[b.content as int+2]==128
                && bits==bytes[b.content as int+1] as int+256))
}
fn usages(bytes:&[u8],v:&der::Tlv)->(out:Option<u16>)
    requires v.valid(bytes@),
    ensures match out {Some(b)=>usage_bits(bytes@,*v,b) && b<512,None=>true},
{
    let b=match der::read(bytes,v.content,3) {Some(b)=>b,None=>return None};
    if b.end!=v.end || (b.end-b.content!=2 && b.end-b.content!=3) {return None;}
    let bits=bytes[b.content+1] as u16;let unused=bytes[b.content];
    if b.end-b.content==3 {
        if unused!=7 || bytes[b.content+2]!=128 {return None;}
        return Some(bits+256);
    }
    if unused>7 {return None;}
    let mask=if unused==0 {1u16} else if unused==1 {2} else if unused==2 {4}
        else if unused==3 {8} else if unused==4 {16} else if unused==5 {32}
        else if unused==6 {64} else {128};
    if bits%(2*mask)!=mask {return None;}
    Some(bits)
}
pub open spec fn ski(bytes:Seq<u8>,v:der::Tlv,t:der::Tlv)->bool {
    der::tlv(bytes,v.content as int,4,t) && t.end==v.end && t.end-t.content==20
}
pub open spec fn aki(bytes:Seq<u8>,v:der::Tlv,t:der::Tlv)->bool {
    exists|s:der::Tlv| der::tlv(bytes,v.content as int,48,s) && s.end==v.end
        && der::tlv(bytes,s.content as int,128,t) && t.end==s.end && t.end-t.content==20
}
fn key_id(bytes:&[u8],v:&der::Tlv,authority:bool)->(out:Option<der::Tlv>)
    requires v.valid(bytes@),
    ensures match out {Some(t)=>t.valid(bytes@) && if authority {aki(bytes@,*v,t)} else {ski(bytes@,*v,t)},None=>true},
{
    let (start,tag)=if authority {
        let s=match der::read(bytes,v.content,48) {Some(s)=>s,None=>return None};
        if s.end!=v.end {return None;}(s.content,128u8)
    } else {(v.content,4u8)};
    let t=match der::read(bytes,start,tag) {Some(t)=>t,None=>return None};
    if t.end!=v.end || t.end-t.content!=20 {return None;}
    Some(t)
}
pub open spec fn extension_id(bytes:Seq<u8>,e:der::Extension,id:u8)->bool {
    id<5 && bytes.subrange(e.oid.content as int,e.oid.end as int)
        ==seq![85u8,29u8,if id==0 {19u8} else if id==1 {15u8} else if id==2 {14u8} else if id==3 {35u8} else {31u8}]
}
fn identify(bytes:&[u8],e:&der::Extension)->(out:Option<u8>)
    requires der::extension(bytes@,e.outer.start as int,*e),
    ensures match out {Some(id)=>extension_id(bytes@,*e,id),None=>true},
{
    let oid=e.oid.contents(bytes);
    if equal(oid,&[85,29,19]) {Some(0)} else if equal(oid,&[85,29,15]) {Some(1)}
    else if equal(oid,&[85,29,14]) {Some(2)} else if equal(oid,&[85,29,35]) {Some(3)}
    else if equal(oid,&[85,29,31]) {Some(4)} else {None}
}
#[derive(Clone,Copy,Debug)]
pub struct Extensions {pub basic:Basic,pub usage:u16,pub ski:Option<der::Tlv>,pub aki:Option<der::Tlv>}
#[derive(Clone,Copy)]
struct State {seen:[bool;5],attrs:Extensions}
pub open spec fn attrs_valid(bytes:Seq<u8>,a:Extensions)->bool {
    a.basic.maximum<=16 && a.usage<512
        && match a.ski {Some(s)=>s.valid(bytes),None=>true}
        && match a.aki {Some(s)=>s.valid(bytes),None=>true}
}
pub open spec fn extension_update(bytes:Seq<u8>,e:der::Extension,id:u8,before:Extensions,after:Extensions)->bool {
    &&& extension_id(bytes,e,id)
    &&& if id==0 {e.critical && basic(bytes,e.value,after.basic)
        && after.usage==before.usage && after.ski==before.ski && after.aki==before.aki}
    else if id==1 {usage_bits(bytes,e.value,after.usage) && after.basic==before.basic
        && after.ski==before.ski && after.aki==before.aki}
    else if id==2 {!e.critical && after.basic==before.basic && after.usage==before.usage
        && after.aki==before.aki && match after.ski {Some(t)=>ski(bytes,e.value,t),None=>false}}
    else if id==3 {!e.critical && after.basic==before.basic && after.usage==before.usage
        && after.ski==before.ski && match after.aki {Some(t)=>aki(bytes,e.value,t),None=>false}}
    else {!e.critical && before==after}
}
pub open spec fn extensions_from(bytes:Seq<u8>,at:int,end:int,seen:Seq<bool>,before:Extensions,after:Extensions)->bool
    decreases end-at,
{
    if at==end {seen[0] && seen[1] && before==after}
    else {at<end && exists|e:der::Extension,id:u8,next:Extensions|
        der::extension(bytes,at,e) && e.outer.end<=end && id<5 && !seen[id as int]
            && extension_update(bytes,e,id,before,next)
            && extensions_from(bytes,e.outer.end as int,end,seen.update(id as int,true),next,after)}
}
fn scan_extensions(bytes:&[u8],at:usize,end:usize,state:State)->(out:Option<Extensions>)
    requires at<=end<=bytes@.len(),attrs_valid(bytes@,state.attrs),
    ensures match out {Some(a)=>attrs_valid(bytes@,a) && extensions_from(bytes@,at as int,end as int,state.seen@,state.attrs,a),None=>true},
    decreases end-at,
{
    if at==end {if state.seen[0] && state.seen[1] {return Some(state.attrs);} else {return None;}}
    let e=match der::read_extension(bytes,at) {Some(e)=>e,None=>return None};
    if e.outer.end>end {return None;}
    let id=match identify(bytes,&e) {Some(id)=>id,None=>return None};
    if state.seen[id as usize] {return None;}
    let mut next=state;
    if id==0 {
        if !e.critical {return None;}
        next.attrs.basic=match basic_constraints(bytes,&e.value) {Some(b)=>b,None=>return None};
    } else if id==1 {
        next.attrs.usage=match usages(bytes,&e.value) {Some(u)=>u,None=>return None};
    } else if id==2 {
        if e.critical {return None;}
        next.attrs.ski=match key_id(bytes,&e.value,false) {Some(s)=>Some(s),None=>return None};
    } else if id==3 {
        if e.critical {return None;}
        next.attrs.aki=match key_id(bytes,&e.value,true) {Some(s)=>Some(s),None=>return None};
    } else {if e.critical {return None;}}
    next.seen[id as usize]=true;
    proof {assert(extension_update(bytes@,e,id,state.attrs,next.attrs));}
    let a=match scan_extensions(bytes,e.outer.end,end,next) {Some(a)=>a,None=>return None};
    proof {assert(der::extension(bytes@,at as int,e) && e.outer.end<=end && id<5 && !state.seen@[id as int]
        && extension_update(bytes@,e,id,state.attrs,next.attrs)
        && extensions_from(bytes@,e.outer.end as int,end as int,state.seen@.update(id as int,true),next.attrs,a));}
    Some(a)
}
pub open spec fn empty_attrs()->Extensions {
    Extensions{basic:Basic{ca:false,maximum:0},usage:0,ski:None,aki:None}
}
pub open spec fn extensions(bytes:Seq<u8>,ext:der::Tlv,a:Extensions)->bool {
    exists|s:der::Tlv| der::tlv(bytes,ext.content as int,48,s) && s.end==ext.end
        && extensions_from(bytes,s.content as int,s.end as int,seq![false,false,false,false,false],empty_attrs(),a)
}
fn parse_extensions(bytes:&[u8],ext:&der::Tlv)->(out:Option<Extensions>)
    requires ext.valid(bytes@),
    ensures match out {Some(a)=>attrs_valid(bytes@,a) && extensions(bytes@,*ext,a),None=>true},
{
    let s=match der::read(bytes,ext.content,48) {Some(s)=>s,None=>return None};
    if s.end!=ext.end {return None;}
    let state=State{seen:[false;5],attrs:Extensions{basic:Basic{ca:false,maximum:0},usage:0,ski:None,aki:None}};
    proof {assert(state.seen@ =~= seq![false,false,false,false,false]);}
    let a=match scan_extensions(bytes,s.content,s.end,state) {Some(a)=>a,None=>return None};
    proof {assert(der::tlv(bytes@,ext.content as int,48,s) && s.end==ext.end
        && extensions_from(bytes@,s.content as int,s.end as int,seq![false,false,false,false,false],empty_attrs(),a));}
    Some(a)
}
pub open spec fn positive(bytes:Seq<u8>,t:der::Tlv)->bool {
    t.valid(bytes) && t.content<t.end && bytes[t.content as int]<128
        && (bytes[t.content as int]>0 || (t.content+1<t.end && bytes[t.content as int+1]>=128))
}
fn positive_integer(bytes:&[u8],t:&der::Tlv)->(ok:bool)
    requires t.valid(bytes@),
    ensures ok==positive(bytes@,*t),
{
    t.content<t.end && bytes[t.content]<128
        && (bytes[t.content]>0 || (t.end-t.content>1 && bytes[t.content+1]>=128))
}
pub open spec fn scalar(bytes:Seq<u8>,t:der::Tlv,out:Seq<u8>)->bool {
    &&& der::tlv(bytes,t.start as int,2,t) && positive(bytes,t) && out.len()==48
    &&& {let start=t.content as int+(if bytes[t.content as int]==0 {1int} else {0int});
        0<t.end as int-start<=48 && out==Seq::new((48-(t.end as int-start)) as nat,|i:int|0u8)+bytes.subrange(start,t.end as int)}
}
fn scalar_bytes(bytes:&[u8],at:usize)->(result:Option<(der::Tlv,[u8;48])>)
    requires at<=bytes@.len(),
    ensures match result {Some((t,b))=>t.start==at && scalar(bytes@,t,b@),None=>true},
{
    let t=match der::read(bytes,at,2) {Some(t)=>t,None=>return None};
    if !positive_integer(bytes,&t) {return None;}
    let start=if bytes[t.content]==0 {t.content+1} else {t.content};
    let len=t.end-start;if len>48 {return None;}
    let mut out=[0u8;48];let mut i=0usize;
    while i<len
        invariant i<=len<=48,start+len==t.end,t.end<=bytes@.len(),
            forall|j:int| 0<=j<48-len ==> out@[j]==0,
            forall|j:int| 0<=j<i ==> #[trigger] out@[48-len+j]==bytes@[start+j],
        decreases len-i,
    {out[48-len+i]=bytes[start+i];i+=1;}
    proof {
        let expected=Seq::new((48-len) as nat,|i:int|0u8)+bytes@.subrange(start as int,t.end as int);
        assert forall|j:int| 0<=j<48 implies out@[j]==#[trigger] expected[j] by {
            if j<48-len {} else {assert(out@[48-len+(j-(48-len))]==bytes@[start+(j-(48-len))]);}
        }
        assert(out@ =~= expected);
    }
    Some((t,out))
}
pub open spec fn signature_bytes(bytes:Seq<u8>,c:der::Certificate,out:Seq<u8>)->bool {
    exists|s:der::Tlv| #[trigger] der::tlv(bytes,c.signature.content as int+1,48,s) && s.end==c.signature.end
        && exists|r:der::Tlv,rb:Seq<u8>| r.start==s.content && #[trigger] scalar(bytes,r,rb)
        && exists|t:der::Tlv,sb:Seq<u8>| t.start==r.end && #[trigger] scalar(bytes,t,sb) && t.end==s.end && out==rb+sb
}
fn certificate_signature(bytes:&[u8],c:&der::Certificate)->(out:Option<[u8;96]>)
    requires der::certificate(bytes@,*c),
    ensures match out {Some(b)=>signature_bytes(bytes@,*c,b@),None=>true},
{
    let s=match der::read(bytes,c.signature.content+1,48) {Some(s)=>s,None=>return None};
    if s.end!=c.signature.end {return None;}
    let (r,rb)=match scalar_bytes(bytes,s.content) {Some(x)=>x,None=>return None};
    let (t,sb)=match scalar_bytes(bytes,r.end) {Some(x)=>x,None=>return None};
    if t.end!=s.end {return None;}
    let mut out=[0u8;96];let mut i=0usize;
    while i<48
        invariant i<=48,forall|j:int| 0<=j<i ==> out@[j]==rb@[j] && out@[48+j]==sb@[j],
        decreases 48-i,
    {out[i]=rb[i];out[48+i]=sb[i];i+=1;}
    proof {assert(out@ =~= rb@+sb@);}
    Some(out)
}
#[derive(Clone,Copy,Debug)]
pub struct Profile {pub certificate:der::Certificate,pub fields:der::Fields,pub point:der::Tlv,
    pub not_before:u64,pub not_after:u64,pub extensions:Extensions,pub signature:[u8;96]}
pub open spec fn profile_spans(bytes:Seq<u8>,p:Profile)->bool {
    p.fields.subject.valid(bytes) && p.fields.issuer.valid(bytes)
        && p.certificate.tbs.valid(bytes) && p.point.valid(bytes) && p.point.content<p.point.end
        && attrs_valid(bytes,p.extensions)
}
#[verifier::opaque]
pub open spec fn certificate_profile(bytes:Seq<u8>,p:Profile)->bool {
    &&& der::fields(bytes,p.certificate,p.fields)
    &&& positive(bytes,p.fields.serial) && p.fields.serial.end-p.fields.serial.content<=21
        && (p.fields.serial.end-p.fields.serial.content<=20 || bytes[p.fields.serial.content as int]==0)
    &&& bytes.subrange(p.fields.algorithm.content as int,p.fields.algorithm.end as int)
        ==seq![6u8,8u8,42u8,134u8,72u8,206u8,61u8,4u8,3u8,3u8]
    &&& p.fields.issuer.content<p.fields.issuer.end && p.fields.subject.content<p.fields.subject.end
    &&& der::p384(bytes,p.fields.spki)
    &&& (exists|a:der::Tlv| der::tlv(bytes,p.fields.spki.content as int,48,a)
        && der::tlv(bytes,a.end as int,3,p.point) && p.point.end==p.fields.spki.end
        && p.point.content<p.point.end && bytes[p.point.content as int]==0)
    &&& crate::p384_signature::point_encoding(point_bytes(bytes,p))
    &&& validity(bytes,p.fields.validity,p.not_before,p.not_after)
    &&& attrs_valid(bytes,p.extensions) && extensions(bytes,p.fields.extensions,p.extensions)
    &&& signature_bytes(bytes,p.certificate,p.signature@)
}
fn serial_number(bytes:&[u8],serial:&der::Tlv)->(ok:bool)
    requires serial.valid(bytes@),
    ensures ok==(positive(bytes@,*serial) && serial.end-serial.content<=21
        && (serial.end-serial.content<=20 || bytes@[serial.content as int]==0)),
{
    positive_integer(bytes,serial) && serial.end-serial.content<=21
        && (serial.end-serial.content<=20 || bytes[serial.content]==0)
}
fn signature_algorithm(bytes:&[u8],algorithm:&der::Tlv)->(ok:bool)
    requires algorithm.valid(bytes@),
    ensures ok==(bytes@.subrange(algorithm.content as int,algorithm.end as int)
        ==seq![6u8,8u8,42u8,134u8,72u8,206u8,61u8,4u8,3u8,3u8]),
{equal(algorithm.contents(bytes),&[6,8,42,134,72,206,61,4,3,3])}
pub fn profile(bytes:&[u8])->(out:Option<Profile>)
    ensures match out {Some(p)=>certificate_profile(bytes@,p) && profile_spans(bytes@,p)
        && crate::p384_signature::point_encoding(point_bytes(bytes@,p)),None=>true},
{
    let c=match der::decode(bytes) {Some(c)=>c,None=>return None};
    let f=match der::read_fields(bytes,&c) {Some(f)=>f,None=>return None};
    if !serial_number(bytes,&f.serial) {return None;}
    if !signature_algorithm(bytes,&f.algorithm) {return None;}
    if f.issuer.content==f.issuer.end || f.subject.content==f.subject.end {return None;}
    if !der::p384_key(bytes,&f.spki) {return None;}
    let a=match der::read(bytes,f.spki.content,48) {Some(a)=>a,None=>return None};
    let point=match der::read(bytes,a.end,3) {Some(p)=>p,None=>return None};
    if point.end!=f.spki.end || point.content==point.end || bytes[point.content]!=0 {return None;}
    if !crate::p384_signature::canonical_point(&bytes[point.content+1..point.end]) {return None;}
    assert(crate::p384_signature::point_encoding(bytes@.subrange(point.content as int+1,point.end as int)));
    let (not_before,not_after)=match validity_period(bytes,&f.validity) {Some(t)=>t,None=>return None};
    let extensions=match parse_extensions(bytes,&f.extensions) {Some(e)=>e,None=>return None};
    let signature=match certificate_signature(bytes,&c) {Some(s)=>s,None=>return None};
    proof {reveal(certificate_profile);}
    Some(Profile{certificate:c,fields:f,point,not_before,not_after,extensions,signature})
}
pub trait Primitives {
    spec fn sha384(bytes:Seq<u8>)->[u8;48];
    spec fn signature_valid(&self,point:Seq<u8>,digest:[u8;48],signature:Seq<u8>)->bool;
    fn hash384(&self,bytes:&[u8])->(out:Option<[u8;48]>)
        ensures match out {Some(d)=>d==Self::sha384(bytes@),None=>true};
    /// Public point is a checked X9.62 encoded P-384 point; the primitive checks
    /// curve membership and ECDSA arithmetic on the exact 96-byte r||s input.
    fn verify_signature(&self,point:&[u8],digest:&[u8;48],signature:&[u8])->(ok:bool)
        requires signature@.len()==96,
        ensures ok==self.signature_valid(point@,*digest,signature@);
}
pub open spec fn point_bytes(bytes:Seq<u8>,p:Profile)->Seq<u8> {
    bytes.subrange(p.point.content as int+1,p.point.end as int)
}
pub open spec fn tbs_bytes(bytes:Seq<u8>,p:Profile)->Seq<u8> {
    bytes.subrange(p.certificate.tbs.start as int,p.certificate.tbs.end as int)
}
pub open spec fn ca(p:Profile,remaining:int)->bool {
    p.extensions.basic.ca && p.extensions.usage as int/4%2==1 && remaining<=p.extensions.basic.maximum
}
pub open spec fn leaf(p:Profile)->bool {
    !p.extensions.basic.ca && p.extensions.usage as int%256/128==1 && p.extensions.usage as int%8<2
}
pub open spec fn current(p:Profile,now:u64)->bool {p.not_before<=now<=p.not_after}
pub open spec fn names_and_ids(parent:Seq<u8>,pp:Profile,child:Seq<u8>,cp:Profile)->bool {
    &&& parent.subrange(pp.fields.subject.start as int,pp.fields.subject.end as int)
        ==child.subrange(cp.fields.issuer.start as int,cp.fields.issuer.end as int)
    &&& match cp.extensions.aki {
        Some(a)=>match pp.extensions.ski {
            Some(s)=>child.subrange(a.content as int,a.end as int)==parent.subrange(s.content as int,s.end as int),
            None=>false},
        None=>true,
    }
}
pub open spec fn link<P:Primitives>(p:&P,parent:Seq<u8>,pp:Profile,child:Seq<u8>,cp:Profile)->bool {
    names_and_ids(parent,pp,child,cp)
        && crate::p384_signature::valid(cp.signature@)
        && p.signature_valid(point_bytes(parent,pp),P::sha384(tbs_bytes(child,cp)),cp.signature@)
}
fn verify_link<P:Primitives>(p:&P,parent:&[u8],pp:&Profile,child:&[u8],cp:&Profile)->(ok:bool)
    requires certificate_profile(parent@,*pp),certificate_profile(child@,*cp),
        profile_spans(parent@,*pp),profile_spans(child@,*cp),
    ensures ok ==> link(p,parent@,*pp,child@,*cp),
{
    if !equal(&parent[pp.fields.subject.start..pp.fields.subject.end],&child[cp.fields.issuer.start..cp.fields.issuer.end]) {return false;}
    if let Some(a)=cp.extensions.aki {
        let s=match pp.extensions.ski {Some(s)=>s,None=>return false};
        if !equal(a.contents(child),s.contents(parent)) {return false;}
    }
    let digest=match p.hash384(&child[cp.certificate.tbs.start..cp.certificate.tbs.end]) {Some(d)=>d,None=>return false};
    crate::p384_signature::verify(p,&parent[pp.point.content+1..pp.point.end],&digest,&cp.signature)
}
#[derive(Debug,PartialEq,Eq)]
pub enum Rejection {Empty,TooLong,Root,Profile,Time,Ca,PathLength,Link,Leaf}
pub struct LeafKey<'a> {point:&'a [u8]}
impl<'a> LeafKey<'a> {
    pub closed spec fn bytes(&self)->Seq<u8> {self.point@}
    pub fn point(&self)->(out:&'a [u8]) ensures out@==self.bytes(), {self.point}
}
pub open spec fn chain_profiles<P:Primitives>(p:&P,root:Seq<u8>,chain:Seq<Seq<u8>>,now:u64,ps:Seq<Profile>)->bool {
    &&& 0<chain.len()<=16 && chain[0]==root && ps.len()==chain.len()
    &&& forall|i:int| 0<=i<chain.len() ==> certificate_profile(#[trigger] chain[i],ps[i])
        && current(ps[i],now) && ca(ps[i],chain.len() as int-i-1)
    &&& forall|i:int| 1<=i<chain.len() ==> link(p,chain[i-1],ps[i-1],#[trigger] chain[i],ps[i])
}
pub open spec fn certified<P:Primitives>(p:&P,root:Seq<u8>,leaf_der:Seq<u8>,chain:Seq<Seq<u8>>,now:u64,key:Seq<u8>)->bool {
    exists|ps:Seq<Profile>,lp:Profile| chain_profiles(p,root,chain,now,ps)
        && certificate_profile(leaf_der,lp) && current(lp,now) && leaf(lp)
        && link(p,chain.last(),ps.last(),leaf_der,lp) && key==point_bytes(leaf_der,lp)
}
/// The supported path is in documented Nitro cabundle order: exact pinned
/// root first, then every intermediate, and the separate signing leaf last.
/// Counting all intermediate CAs is at least as strict as exempting self-issued
/// intermediates from pathLen. No generic alternate-path search is performed.
pub fn verify<'a,P:Primitives>(p:&P,root:&[u8],leaf_der:&'a [u8],chain:&Vec<&[u8]>,now:u64)
    ->(out:Result<LeafKey<'a>,Rejection>)
    ensures match out {Ok(key)=>certified(p,root@,leaf_der@,chain@.map(|i:int,b:&[u8]| b@),now,key.bytes())
        && crate::p384_signature::point_encoding(key.bytes()),Err(_)=>true},
{
    if chain.len()==0 {return Err(Rejection::Empty);}
    if chain.len()>16 {return Err(Rejection::TooLong);}
    if !equal(chain[0],root) {return Err(Rejection::Root);}
    let mut profiles=Vec::<Profile>::new();let mut i=0usize;
    while i<chain.len()
        invariant 0<chain@.len()<=16,chain@[0]@==root@,i<=chain@.len(),profiles@.len()==i,
            forall|j:int| 0<=j<i ==> certificate_profile(#[trigger] chain@[j]@,profiles@[j]) && profile_spans(chain@[j]@,profiles@[j])
                && current(profiles@[j],now) && ca(profiles@[j],chain@.len() as int-j-1),
            forall|j:int| 1<=j<i ==> link(p,chain@[j-1]@,profiles@[j-1],#[trigger] chain@[j]@,profiles@[j]),
        decreases chain.len()-i,
    {
        let cp=match profile(chain[i]) {Some(cp)=>cp,None=>return Err(Rejection::Profile)};
        if now<cp.not_before || now>cp.not_after {return Err(Rejection::Time);}
        if !cp.extensions.basic.ca || cp.extensions.usage/4%2!=1 {return Err(Rejection::Ca);}
        if (cp.extensions.basic.maximum as usize)<chain.len()-i-1 {return Err(Rejection::PathLength);}
        if i>0 && !verify_link(p,chain[i-1],&profiles[i-1],chain[i],&cp) {return Err(Rejection::Link);}
        profiles.push(cp);i+=1;
    }
    let lp=match profile(leaf_der) {Some(lp)=>lp,None=>return Err(Rejection::Profile)};
    if now<lp.not_before || now>lp.not_after {return Err(Rejection::Time);}
    if lp.extensions.basic.ca || lp.extensions.usage%256/128!=1 || lp.extensions.usage%8>=2 {return Err(Rejection::Leaf);}
    let last=chain.len()-1;
    if !verify_link(p,chain[last],&profiles[last],leaf_der,&lp) {return Err(Rejection::Link);}
    let key=LeafKey{point:&leaf_der[lp.point.content+1..lp.point.end]};
    proof {
        let cs=chain@.map(|i:int,b:&[u8]| b@);
        assert(chain_profiles(p,root@,cs,now,profiles@));
        assert(chain_profiles(p,root@,cs,now,profiles@) && certificate_profile(leaf_der@,lp)
            && current(lp,now) && leaf(lp) && link(p,cs.last(),profiles@.last(),leaf_der@,lp)
            && key.bytes()==point_bytes(leaf_der@,lp));
    }
    Ok(key)
}

}
