use vstd::prelude::*;
use alloc::vec::Vec;
use crate::{encoder_access as access,effects::{self,Io},offer};

verus! {
pub type Bytes=Seq<u8>;
pub struct Edge {pub owner:usize,pub base:u64,pub pc:u64,pub next:u64,pub address:u64,pub width:u32}
pub open spec fn identifies(e:Edge,prompt:int)->bool {
    (prompt==0 && e.pc==0x38edec && e.next==0x38ee00 && e.width==0) ||
    match access::shape(e.pc) {Some((w,lo,hi))=>e.width==w && e.next==e.pc as int+4
        && access::eligible(e.base,access::Cut::Tail{address:e.address,width:e.width,low:lo,high:hi},prompt),None=>false}
}
pub struct Header {owner:usize,wire:[u8;4],size:u32,done:usize,packet:Ghost<Bytes>,base:Ghost<Bytes>}
impl Header{
    pub closed spec fn packet(&self)->Bytes{self.packet@}
    pub closed spec fn owner(&self)->usize{self.owner}
    pub closed spec fn wire(&self)->Bytes{self.wire@}
    pub closed spec fn size(&self)->u32{self.size}
    pub closed spec fn done(&self)->usize{self.done}
    pub closed spec fn base(&self)->Bytes{self.base@}
    pub open spec fn valid(&self)->bool{self.done()<=4 && self.wire()==offer::word_bytes(self.size())}
    pub open spec fn cursor(&self,word:Bytes)->bool{self.valid() && word==self.base()+self.wire().take(self.done() as int)}
}
// The evidence provider attributes the retired accesses. No submitted body,
// awaited packet or response is an input to this public constructor.
pub enum Began {Wait(crate::private_peer::SealReady),Started(Header)}
pub fn begin<I:Io>(grant:crate::private_peer::SealReady,e:&Edge,out:&I)->(r:Began)
    ensures e.owner!=grant.owner() ==> r is Wait,
        r matches Began::Wait(s) ==> s==grant,
        forall|n:int| e.owner==grant.owner() && #[trigger] identifies(*e,n) ==> r is Started && r->Started_0.size()==n+33,
        r matches Began::Started(h) ==> h.owner()==grant.owner() && h.packet()==grant.packet() && h.valid() && h.done()==0 && h.base()==out.observed(),
{
    let owner=grant.locator();
    if e.owner!=owner{return Began::Wait(grant);}
    let n=match access::observe_edge(e.base,e.pc,e.next,e.address,e.width){Some(n)=>n,None=>return Began::Wait(grant)};
    let mut wire=[0u8;4];offer::write_word(&mut wire,0,n);
    assert(wire@.subrange(0,4) =~= wire@);
    Began::Started(Header{owner,wire,size:n,done:0,packet:Ghost(grant.packet()),base:Ghost(out.observed())})
}
pub fn emit<I:Io>(mut h:Header,out:&mut I,quota:usize)->(r:Option<Header>)
    requires h.cursor(old(out).observed()),
    ensures r matches Some(next) ==> next.cursor(final(out).observed()) && next.owner()==h.owner()
        && next.base()==h.base() && next.packet()==h.packet() && next.size()==h.size() && next.wire()==h.wire()
        && next.done()==if quota<=4-h.done(){h.done()+quota}else{4},
        r.is_none() ==> effects::prefix(final(out).observed(),h.base()+h.wire())
            && old(out).observed().is_prefix_of(final(out).observed()),
{
    let n=if quota<4-h.done {quota}else{4-h.done};let end=h.done+n;
    if n>0 {
        let bytes=&h.wire[h.done..end];
        let ok=out.write_all(bytes);
        proof {
            let s=choose|s:int| 0<=s<=bytes.len() && out.observed()==old(out).observed()+bytes@.take(s);
            assert(out.observed() =~= h.base@+h.wire@.take(h.done as int+s));
            assert((h.base@+h.wire@).take(out.observed().len() as int) =~= out.observed());
            assert(old(out).observed().is_prefix_of(out.observed()));
            if ok {assert(s==n);assert(out.observed()==h.base@+h.wire@.take(end as int));}
        }
        if !ok{return None;}
    }
    h.done=end;Some(h)
}
pub struct Forwarded {owner:usize,wire:Vec<u8>,base:Ghost<Bytes>}
impl Forwarded {
    pub closed spec fn owner(&self)->usize{self.owner}
    pub closed spec fn bytes(&self)->Bytes{self.wire@}
    pub closed spec fn base(&self)->Bytes{self.base@}
    pub fn matches_owner(&self,owner:usize)->(b:bool) ensures b==(owner==self.owner()),{self.owner==owner}
    pub fn matches(&self,seen:&[u8])->(b:bool) ensures b==(seen@==self.bytes()),{
        if seen.len()!=self.wire.len(){return false;}
        let mut i=0;
        while i<seen.len() invariant i<=seen.len(),seen.len()==self.wire.len(),forall|j:int|0<=j<i ==> seen@[j]==#[trigger] self.wire@[j],
            decreases seen.len()-i,
        {if seen[i]!=self.wire[i]{return false;} i+=1;}
        assert(seen@ =~= self.wire@);true
    }
}
pub fn forward<I:Io>(h:Header,out:&mut I,owner:usize,wire:Vec<u8>)->(r:Option<Forwarded>)
    requires h.cursor(old(out).observed()),
    ensures r matches Some(a) ==> h.done()==4 && h.owner()==owner && a.owner()==owner && a.bytes()==wire@
        && a.base()==h.base() && wire.len()==h.size() && final(out).observed()==h.base()+effects::frame(wire@),
        (owner!=h.owner() || h.done()!=4 || h.size()!=wire.len()) ==> r.is_none() && final(out).observed()==old(out).observed(),
{
    if owner!=h.owner || h.done!=4 || h.size as usize!=wire.len(){return None;}
    if !out.write_all(wire.as_slice()) || !out.flush(){return None;}
    assert(h.wire@.take(4) =~= h.wire@);
    assert(out.observed() =~= h.base@+effects::frame(wire@));
    Some(Forwarded{owner,wire,base:h.base})
}
}
