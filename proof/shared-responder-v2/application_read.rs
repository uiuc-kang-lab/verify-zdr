//! A frame read at the client or server boundary. Transferring the final byte
//! and returning successfully from read_exact are separate scheduler actions.
use confined_boundary::offer;
use vstd::prelude::*;

verus! {
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum Phase { Header, Body, Ready, IoError, LengthError, Taken }
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub struct Status { pub phase:Phase, pub active:bool, pub remaining:usize }
pub type Return=(nat,Seq<u8>,bool);

pub struct Reader {
    maximum:usize,phase:Phase,active:bool,declared:usize,bytes:Vec<u8>,
    calls:Ghost<Seq<Return>>,past:Ghost<Seq<u8>>,
}
impl Reader {
    pub closed spec fn maximum(&self)->usize {self.maximum}
    pub closed spec fn phase(&self)->Phase {self.phase}
    pub closed spec fn active(&self)->bool {self.active}
    pub closed spec fn wire(&self)->Seq<u8> {if self.phase is Taken {self.past@}else{self.bytes@}}
    pub closed spec fn declared(&self)->usize {self.declared}
    pub closed spec fn calls(&self)->Seq<Return> {self.calls@}
    pub open spec fn header(&self)->Return {(4nat,self.wire().take(4),true)}
    pub open spec fn body(&self,ok:bool)->Return {(self.declared() as nat,self.wire().skip(4),ok)}
    pub open spec fn framed(&self)->bool {
        4<=self.wire().len() && self.wire().take(4)==offer::word_bytes(self.declared() as u32)
            && offer::word(self.wire(),0)==self.declared()
    }
    pub open spec fn valid(&self)->bool {
        let (n,w,c)=(self.declared(),self.wire(),self.calls());
        &&& self.maximum()<=61466
        &&& (self.active() ==> matches!(self.phase(),Phase::Header|Phase::Body))
        &&& match self.phase() {
            Phase::Header=>w.len()<=4 && c.len()==0 && (!self.active() ==> w.len()==0),
            Phase::Body=>self.framed() && 0<n<=self.maximum() && w.len()<=4+n
                && (!self.active() ==> w.len()==4) && c==seq![self.header()],
            Phase::Ready|Phase::Taken=>self.framed() && 0<n<=self.maximum() && w.len()==4+n
                && c==seq![self.header(),self.body(true)],
            Phase::LengthError=>self.framed() && w.len()==4 && (n==0 || n>self.maximum())
                && c==seq![self.header()],
            Phase::IoError=>if w.len()<4 {c==seq![(4nat,w,false)]}
                else {self.framed() && 0<n<=self.maximum() && w.len()<4+n && c==seq![self.header(),self.body(false)]},
        }
    }
    pub fn new(maximum:usize)->(r:Self)
        requires maximum<=61466,
        ensures r.valid(),r.maximum()==maximum,r.wire().len()==0,r.phase()==Phase::Header,!r.active(),
    { Self{maximum,phase:Phase::Header,active:false,declared:0,bytes:Vec::new(),calls:Ghost(Seq::empty()),past:Ghost(Seq::empty())} }
    pub open spec fn end(&self)->int {
        match self.phase(){Phase::Header=>4int,Phase::Body=>4+self.declared(),_=>self.wire().len() as int}
    }
    pub fn status(&self)->(s:Status)
        requires self.valid(),ensures s.phase==self.phase(),s.active==self.active(),s.remaining==self.end()-self.wire().len(),
    {
        let n=match self.phase {Phase::Header=>4-self.bytes.len(),Phase::Body=>4+self.declared-self.bytes.len(),_=>0};
        Status{phase:self.phase,active:self.active,remaining:n}
    }
    pub fn enter(&mut self)->(ok:bool)
        requires old(self).valid(),ensures final(self).valid(),final(self).maximum()==old(self).maximum(),final(self).calls()==old(self).calls(),
            final(self).wire()==old(self).wire(),final(self).phase()==old(self).phase(),
            ok==(!old(self).active() && matches!(old(self).phase(),Phase::Header|Phase::Body)),final(self).active()==(old(self).active() || ok),
    {
        if self.active || !matches!(self.phase,Phase::Header|Phase::Body){return false;}
        self.active=true;true
    }
    pub fn progress(&mut self,fragment:&[u8])->(ok:bool)
        requires old(self).valid(),ensures final(self).valid(),final(self).maximum()==old(self).maximum(),final(self).phase()==old(self).phase(),
            final(self).active()==old(self).active(),final(self).calls()==old(self).calls(),
            ok==(old(self).active() && 0<fragment.len()<=old(self).end()-old(self).wire().len()),
            final(self).wire()==if ok{old(self).wire()+fragment@}else{old(self).wire()},
    {
        if !self.active || fragment.len()==0 || fragment.len()>self.status().remaining {return false;}
        let ghost before=self.bytes@;
        self.bytes.extend_from_slice(fragment);
        if matches!(self.phase,Phase::Body){
            assert(self.bytes@.take(4) =~= before.take(4));
            assert forall|i:int| 0<=i<4 implies self.bytes@[i]==before[i] by {}
        }
        true
    }
    pub fn returned(&mut self,success:bool)->(applied:bool)
        requires old(self).valid(),ensures final(self).valid(),final(self).maximum()==old(self).maximum(),final(self).wire()==old(self).wire(),
            applied==(old(self).active() && success==(old(self).end()==old(self).wire().len())),
            !applied ==> *final(self)==*old(self),
            applied ==> !final(self).active() && final(self).calls()==old(self).calls().push(
                if old(self).phase()==Phase::Header {(4nat,old(self).wire(),success)}else{old(self).body(success)}),
            applied ==> final(self).phase()==if !success {Phase::IoError} else if old(self).phase()==Phase::Body {Phase::Ready}
                else if 0<offer::word(old(self).wire(),0)<=old(self).maximum(){Phase::Body}else{Phase::LengthError},
    {
        if !self.active || success!=(self.status().remaining==0){return false;}
        self.active=false;
        if matches!(self.phase,Phase::Header){
            proof {self.calls=Ghost(self.calls@.push((4nat,self.bytes@,success)));}
            if !success {
                self.phase=Phase::IoError;
                assert(self.bytes.len()<4);
                assert(self.calls@ =~= seq![(4nat,self.wire(),false)]);
                assert(self.valid());
                return true;
            }
            self.declared=offer::read_word(&self.bytes,0) as usize;
            proof {offer::canonical_word(self.bytes@,self.declared as u32);assert(self.bytes@.take(4) =~= self.bytes@);}
            assert(self.calls@ =~= seq![self.header()]);
            self.phase=if self.declared==0 || self.declared>self.maximum {Phase::LengthError}else{Phase::Body};
        }else {
            proof {self.calls=Ghost(self.calls@.push(self.body(success)));}
            self.phase=if success {Phase::Ready}else{Phase::IoError};
            assert(self.calls@ =~= seq![self.header(),self.body(success)]);
            assert(self.valid());
        }
        true
    }
    pub fn take(&mut self)->(out:Option<Vec<u8>>)
        requires old(self).valid(),ensures final(self).valid(),final(self).maximum()==old(self).maximum(),
            final(self).calls()==old(self).calls(),final(self).wire()==old(self).wire(),
            out.is_some()==(old(self).phase()==Phase::Ready),
            out matches Some(v) ==> final(self).phase()==Phase::Taken && old(self).wire()==offer::word_bytes(v.len() as u32)+v@
                && v@==old(self).wire().skip(4),
            out.is_none() ==> *final(self)==*old(self),
    {
        if !matches!(self.phase,Phase::Ready){return None;}
        let ghost w=self.bytes@; self.past=Ghost(w);
        let body=self.bytes.split_off(4);
        self.phase=Phase::Taken;
        assert(w.take(4)+body@ =~= w);
        Some(body)
    }
}
}
