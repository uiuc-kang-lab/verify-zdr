//! Public scheduler for one registered responder's second frame.
#[cfg(verus_keep_ghost)] use application_frame::frame;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)] use vstd::view::View as _;

verus! {
#[derive(Copy,Clone,Debug,PartialEq,Eq)]
pub enum Phase { Header, Body, Flush, Flushed, Failed, Taken }
#[derive(Copy,Clone,Debug,PartialEq,Eq)]
pub enum Action { Bytes(usize), Returned(bool), Claim }
#[derive(Debug,PartialEq,Eq)]
pub enum Observation { Bytes(Vec<u8>), Returned(bool), Claim(bool) }
pub enum View { Bytes(Seq<u8>), Returned(bool), Claim(bool) }
impl Observation {
    pub open spec fn view(&self)->View {
        match self {Self::Bytes(bytes)=>View::Bytes(bytes@),Self::Returned(ok)=>View::Returned(*ok),Self::Claim(ok)=>View::Claim(*ok)}
    }
}

pub struct Cursor {
    context:usize,
    wire:Vec<u8>,
    transferred:usize,
    phase:Phase,
}
impl Cursor {
    pub closed spec fn address(&self)->usize {self.context}
    pub closed spec fn wire(&self)->Seq<u8> {self.wire@}
    pub open spec fn body(&self)->Seq<u8> {self.wire().skip(4)}
    pub closed spec fn offset(&self)->usize {self.transferred}
    pub closed spec fn phase(&self)->Phase {self.phase}
    pub open spec fn valid(&self)->bool {
        &&& self.wire().len()==52 && self.wire()==frame(self.body())
        &&& self.offset()<=52
        &&& self.phase()==Phase::Header ==> self.offset()<=4
        &&& self.phase()==Phase::Body ==> self.offset()>=4
        &&& matches!(self.phase(),Phase::Flush|Phase::Flushed|Phase::Taken) ==> self.offset()==52
    }
    pub fn new(ctx:usize,second:[u8;48])->(c:Self)
        ensures c.valid(),c.address()==ctx,c.body()==second@,c.wire()==frame(second@),c.offset()==0,c.phase()==Phase::Header,
    {
        let mut wire=Vec::with_capacity(52);
        let header=[0u8,0,0,48];
        wire.extend_from_slice(&header);
        assert(wire@ =~= header@);
        wire.extend_from_slice(&second);
        assert(wire@.skip(4) =~= second@);
        assert((48u32 >> 24) as u8==0 && (48u32 >> 16) as u8==0 && (48u32 >> 8) as u8==0) by(bit_vector);
        assert(header@ =~= seq![0u8,0u8,0u8,48u8]);
        assert(wire@ =~= header@+second@);
        assert(frame(second@) =~= header@+second@);
        assert(wire@ =~= frame(second@));
        Self{context:ctx,wire,transferred:0,phase:Phase::Header}
    }
    pub fn context(&self)->(ctx:usize) ensures ctx==self.address(), {self.context}
    pub fn status(&self)->(p:Phase) ensures p==self.phase(), {self.phase}
    pub fn position(&self)->(n:usize) ensures n==self.offset(), {self.transferred}

    pub fn step(&mut self,action:Action)->(out:Observation)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).address()==old(self).address(),final(self).wire()==old(self).wire(),
            final(self).phase()==next_phase(*old(self),action),final(self).offset()==next_offset(*old(self),action),
            out.view()==output(*old(self),action),
    {
        let end=match self.phase {Phase::Header=>4,Phase::Body=>52,_=>self.transferred};
        match action {
            Action::Bytes(n)=>{
                let mut bytes=Vec::new();
                if n<=end-self.transferred {
                    let next=self.transferred+n;
                    bytes.extend_from_slice(&self.wire[self.transferred..next]);
                    self.transferred=next;
                }
                assert(bytes@ =~= self.wire@.subrange(old(self).transferred as int,self.transferred as int));
                Observation::Bytes(bytes)
            },
            Action::Returned(ok)=>{
                if !matches!(self.phase,Phase::Header|Phase::Body|Phase::Flush) || (ok && self.transferred!=end) {
                    return Observation::Returned(false);
                }
                self.phase=if !ok{Phase::Failed}else{match self.phase{Phase::Header=>Phase::Body,Phase::Body=>Phase::Flush,_=>Phase::Flushed}};
                Observation::Returned(true)
            },
            Action::Claim=>{
                if !matches!(self.phase,Phase::Flushed) {return Observation::Claim(false);}
                self.phase=Phase::Taken;
                Observation::Claim(true)
            },
        }
    }
}
pub open spec fn limit(c:Cursor)->int {match c.phase(){Phase::Header=>4,Phase::Body=>52,_=>c.offset() as int}}
pub open spec fn accepts_return(c:Cursor,ok:bool)->bool {
    matches!(c.phase(),Phase::Header|Phase::Body|Phase::Flush) && (!ok || c.offset()==limit(c))
}
pub open spec fn next_offset(c:Cursor,a:Action)->usize {
    match a {Action::Bytes(n) if n<=limit(c)-c.offset()=>(c.offset()+n) as usize,_=>c.offset()}
}
pub open spec fn next_phase(c:Cursor,a:Action)->Phase {
    match a {
        Action::Returned(ok) if accepts_return(c,ok)=>if !ok{Phase::Failed}else{
            match c.phase(){Phase::Header=>Phase::Body,Phase::Body=>Phase::Flush,_=>Phase::Flushed}
        },
        Action::Claim if c.phase()==Phase::Flushed=>Phase::Taken,
        _=>c.phase(),
    }
}
pub open spec fn output(c:Cursor,a:Action)->View {
    match a {
        Action::Bytes(_)=>View::Bytes(c.wire().subrange(c.offset() as int,next_offset(c,a) as int)),
        Action::Returned(ok)=>View::Returned(accepts_return(c,ok)),
        Action::Claim=>View::Claim(c.phase()==Phase::Flushed),
    }
}
}
