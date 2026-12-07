//! Byte demand of one observer poll, independent of a receipt digest's value.
use vstd::prelude::*;
use crate::{effects::Hash, offer, receipt_gate::{self as gate, Leakage}, transcript::{self, History, Poll}};

verus! {
pub struct Input {pub leak:Leakage,pub request:Seq<u8>,pub received:Seq<u8>}
pub struct Demand {
    pub request:Seq<u8>,pub header:Seq<u8>,pub lo:nat,pub hi:nat,
}
impl Demand {
    pub open spec fn hashes(self)->bool { self.lo<self.hi }
    pub open spec fn bytes(self,digest:[u8;32])->Seq<u8> {
        self.request+self.header+digest@.subrange(self.lo as int,self.hi as int)
    }
}
pub open spec fn position(pos:nat,base:nat,len:nat)->int {
    if pos<=base {0} else if pos>=base+len {len as int} else {pos-base}
}
pub open spec fn window(bytes:Seq<u8>,base:nat,start:nat,end:nat)->Seq<u8> {
    bytes.subrange(position(start,base,bytes.len()),position(end,base,bytes.len()))
}
pub open spec fn demand(p:Input,start:nat,limit:nat)->Demand {
    let req=gate::request_prefix(p.leak,p.request);
    let count=gate::receipt_count(p.leak,p.request);
    let headers=if count<4 {count} else {4nat};
    let payload=(count-headers) as nat;
    let hdr=offer::word_bytes(32).take(headers as int);
    let end=start+limit;
    let lo=position(start,req.len()+headers,payload) as nat;
    let hi=position(end,req.len()+headers,payload) as nat;
    Demand {request:window(req,0,start,end),header:window(hdr,req.len(),start,end),
        lo:if lo==hi {0nat} else {lo},hi:if lo==hi {0nat} else {hi}}
}

/// A zero-limit or past-end poll cannot consult the digest. The last
/// condition is strict: writing exactly the four header bytes costs zero.
pub proof fn digest_threshold(p:Input,start:nat,limit:nat)
    ensures ({
        let first=gate::request_prefix(p.leak,p.request).len();
        let count=gate::receipt_count(p.leak,p.request);
        demand(p,start,limit).hashes() <==> count>4 && limit>0 && start<first+count && start+limit>first+4
    }),
{}

proof fn split_window(a:Seq<u8>,b:Seq<u8>,base:nat,s:nat,e:nat)
    requires s<=e,
    ensures window(a+b,base,s,e)==window(a,base,s,e)+window(b,base+a.len(),s,e),
{
    let left=window(a,base,s,e); let right=window(b,base+a.len(),s,e);
    let both=window(a+b,base,s,e);
    assert forall|i:int| 0<=i<both.len() implies both[i]==(left+right)[i] by {
        if i<left.len() {} else {}
    }
    assert(both =~= left+right);
}

#[verifier::rlimit(20)]
pub proof fn poll_bytes<D:Hash>(p:Input,h:History,poll:Poll)
    ensures ({
        let d=demand(p,transcript::consumed(h,poll.lane),poll.limit);
        &&& 0<=d.lo<=d.hi<=32
        &&& d.bytes(D::digest(p.received))==transcript::next(h,poll,gate::simulate::<D>(p.leak,p.request,p.received)).bytes
    }),
{
    let req=gate::request_prefix(p.leak,p.request);
    let n=gate::receipt_count(p.leak,p.request);
    let headers=if n<4 {n} else {4nat};
    let hdr=offer::word_bytes(32).take(headers as int);
    let len=(n-headers) as nat;
    let dg=D::digest(p.received)@;
    let payload=dg.take(len as int);
    let start=transcript::consumed(h,poll.lane); let end=start+poll.limit;
    assert(n<=36);
    if n>=4 {assert(hdr =~= offer::word_bytes(32));}
    if n>=36 {assert(payload =~= dg);}
    assert(gate::receipt_prefix::<D>(p.received,n) =~= hdr+payload);
    let all=gate::simulate::<D>(p.leak,p.request,p.received);
    assert(all =~= (req+hdr)+payload);
    split_window(req+hdr,payload,0,start,end);
    split_window(req,hdr,0,start,end);
    let d=demand(p,start,poll.limit);
    assert(window(payload,req.len()+headers,start,end) =~= dg.subrange(d.lo as int,d.hi as int));
    assert(transcript::next(h,poll,all).bytes =~= window(all,0,start,end));
}
pub proof fn digest_free(d:Demand,left:[u8;32],right:[u8;32])
    requires d.lo==0,d.hi==0,
    ensures d.bytes(left)==d.bytes(right),
{assert(left@.subrange(0,0) =~= right@.subrange(0,0));}
}
