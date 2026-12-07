use crate::{effects::Hash, offer};
#[cfg(verus_keep_ghost)]
use crate::{composition::Transport, effects, receipt_gate as gate, transcript::SourceReport};
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

/// Accumulate exactly four public header bytes, leaving a coalesced body in the input.
pub struct Header {
    data:[u8;4],
    count:usize,
}

impl Header {
    pub closed spec fn prefix(&self)->Seq<u8> { self.data@.take(self.count as int) }
    pub closed spec fn valid(&self)->bool { self.count<=4 }

    pub fn empty()->(h:Self)
        ensures h.valid(),h.prefix().len()==0,
    { Self{data:[0;4],count:0} }

    pub fn push(&mut self,input:&[u8])->(used:usize)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).prefix()==old(self).prefix()+input@.take(used as int),
            used==if input.len()<=4-old(self).prefix().len(){input.len() as int}else{4-old(self).prefix().len()},
    {
        let space=4-self.count;
        let used=if input.len()<space {input.len()}else{space};
        let mut i=0;
        while i<used
            invariant self.count==old(self).count, self.count<=4, old(self).prefix().len()==self.count,
                used<=4-self.count,i<=used<=input.len(),
                self.data@.take(self.count+i as int)==old(self).prefix()+input@.take(i as int),
            decreases used-i,
        {
            let ghost before=self.data@;
            let ghost at=self.count+i as int;
            self.data[self.count+i]=input[i];
            assert(self.data@.take(at) =~= before.take(at));
            assert(self.data@.take(at+1) =~= before.take(at).push(input@[i as int]));
            assert(input@.take(i as int+1) =~= input@.take(i as int).push(input@[i as int]));
            assert(self.data@.take(self.count+i as int+1) =~= old(self).prefix()+input@.take(i as int+1));
            i+=1;
        }
        self.count+=used;
        used
    }

    pub fn open<D:Hash>(&self)->(out:Option<Capture>)
        requires self.valid(),
        ensures out.is_some()==(self.prefix().len()==4 && 26<=offer::word(self.prefix(),0)<=61466),
            out.is_some() ==> {let c=out.unwrap(); c.valid::<D>() && c.limit()==offer::word(self.prefix(),0)
                && c.bytes().len()==0 && !c.hashed() && c.published()==0},
    {
        if self.count!=4{return None;}
        assert(self.data@ =~= self.prefix());
        Capture::start::<D>(&self.data)
    }
}

/// One response frame on one addressed, post-request client connection.
pub struct Capture {
    expected: usize,
    body: Vec<u8>,
    offset: usize,
    digest: Option<[u8; 32]>,
}

pub open spec fn wire<D:Hash>(response:Seq<u8>) -> Seq<u8> {
    offer::word_bytes(32) + D::digest(response)@
}

impl Capture {
    pub closed spec fn limit(&self) -> nat { self.expected as nat }
    pub closed spec fn bytes(&self) -> Seq<u8> { self.body@ }
    pub closed spec fn published(&self) -> nat { self.offset as nat }
    pub closed spec fn hashed(&self) -> bool { self.digest.is_some() }
    pub closed spec fn valid<D:Hash>(&self) -> bool {
        &&& 26 <= self.expected <= 61466
        &&& self.body.len() <= self.expected
        &&& self.offset <= 36
        &&& self.offset > 0 ==> self.body.len() == self.expected
        &&& self.digest.is_some() == (self.offset > 4)
        &&& self.digest.is_some() ==> self.digest.unwrap() == D::digest(self.body@)
    }

    pub fn start<D:Hash>(header:&[u8;4]) -> (out:Option<Self>)
        ensures out.is_some() == (26 <= offer::word(header@,0) <= 61466),
            out.is_some() ==> {let c=out.unwrap(); c.valid::<D>() && c.limit()==offer::word(header@,0)
                && c.bytes().len()==0 && c.published()==0 && !c.hashed()},
    {
        let length=offer::read_word(header,0) as usize;
        if length<26 || length>61466 {return None;}
        Some(Self{expected:length,body:Vec::new(),offset:0,digest:None})
    }

    /// Consume only this frame; a following frame belongs to the caller.
    pub fn fragment<D:Hash>(&mut self,input:&[u8]) -> (used:usize)
        requires old(self).valid::<D>(),
        ensures final(self).valid::<D>(),final(self).limit()==old(self).limit(),
            final(self).published()==old(self).published(), final(self).hashed()==old(self).hashed(),
            used==if input.len()<=old(self).limit()-old(self).bytes().len() {input.len() as int}
                  else {old(self).limit()-old(self).bytes().len()},
            final(self).bytes()==old(self).bytes()+input@.take(used as int),
    {
        let room=self.expected-self.body.len();
        let used=if input.len()<room {input.len()} else {room};
        let mut i=0;
        while i<used
            invariant i<=used<=input.len(),used<=room,room==self.expected-old(self).body.len(),
                self.expected==old(self).expected,self.offset==old(self).offset,self.digest==old(self).digest,
                self.body@==old(self).body@+input@.take(i as int),
            decreases used-i,
        {
            self.body.push(input[i]);
            assert(input@.take(i as int+1) =~= input@.take(i as int).push(input@[i as int]));
            i+=1;
        }
        if self.digest.is_some() {assert(used==0);assert(self.body@ =~= old(self).body@);}
        used
    }

    /// target is cumulative accepted receipt bytes, obtained from public transfer leakage.
    pub fn extend<D:Hash>(&mut self,attempted:bool,target:usize) -> (added:Option<Vec<u8>>)
        requires old(self).valid::<D>(),
        ensures final(self).valid::<D>(),final(self).bytes()==old(self).bytes(), final(self).limit()==old(self).limit(),
            added.is_some()==(attempted && old(self).bytes().len()==old(self).limit() && old(self).published()<=target<=36),
            added.is_none() ==> *old(self)==*final(self),
            added.is_some() ==> final(self).published()==target &&
                added.unwrap()@==wire::<D>(old(self).bytes()).subrange(old(self).published() as int,target as int),
            (!old(self).hashed() && final(self).hashed()) ==
                (added.is_some() && old(self).published()<=4 && target>4),
    {
        if !attempted || self.body.len()!=self.expected || target<self.offset || target>36 {return None;}
        let mut header=[0u8;4];
        offer::write_word(&mut header,0,32);
        assert(header@ =~= offer::word_bytes(32));
        if target>4 && self.digest.is_none() {
            self.digest=Some(D::sha256(&self.body));
        }
        let mut bytes=Vec::new();
        let mut i=self.offset;
        while i<target
            invariant old(self).offset<=i<=target<=36, self.offset==old(self).offset,
                self.body@==old(self).body@, self.expected==old(self).expected,
                header@==offer::word_bytes(32), target>4 ==> self.digest==Some(D::digest(self.body@)),
                bytes@==wire::<D>(self.body@).subrange(self.offset as int,i as int),
            decreases target-i,
        {
            let byte=if i<4 {header[i]} else {self.digest.unwrap()[i-4]};
            assert(byte==wire::<D>(self.body@)[i as int]);
            bytes.push(byte);
            assert(wire::<D>(self.body@).subrange(self.offset as int,i as int+1) =~=
                wire::<D>(self.body@).subrange(self.offset as int,i as int).push(byte));
            i+=1;
        }
        self.offset=target;
        Some(bytes)
    }
}

/// The hash covers the response ciphertext body, excluding its four-byte length.
pub proof fn source_prefix<T:Transport,D:Hash>(r:SourceReport<T>,public:Seq<u8>,from:nat,to:nat)
    requires gate::request_report::<T,D>(r), gate::leakage(r).receipt, public==r.received,
        from<=to<=gate::receipt_count(gate::leakage(r),gate::sent(r)),
    ensures to<=36,
        ({let base=effects::frame(gate::sent(r)).len();
          r.writes().subrange((base+from) as int,(base+to) as int)==wire::<D>(public).subrange(from as int,to as int)}),
{
    gate::reconstruct::<T,D>(r);
    let l=gate::leakage(r);let req=effects::frame(gate::sent(r));let n=gate::receipt_count(l,gate::sent(r));
    assert(req.len()<=l.written<=req.len()+36);
    assert(n<=36);
    assert(gate::receipt_prefix::<D>(public,n) =~= wire::<D>(public).take(n as int));
    assert(r.writes() =~= req+wire::<D>(public).take(n as int));
    assert(r.writes().subrange((req.len()+from) as int,(req.len()+to) as int) =~=
        wire::<D>(public).subrange(from as int,to as int));
}
}
