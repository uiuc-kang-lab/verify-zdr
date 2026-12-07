//! Deterministic answers from reached public buffers; other reads go to the phase provider.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::{ideal,reader,routing as r};

verus! {
pub struct Socket<'a> {
    pub phase:usize,pub offset:usize,pub request:Option<&'a [u8]>,pub response:Option<&'a [u8]>,
}
pub enum Local { ZeroBudget,MissingWorker,Finished,End,Delegate }
impl Local {
    pub open spec fn answer(&self)->Option<r::Answer> {
        match self {Self::ZeroBudget=>Some(r::Answer::ZeroBudget),Self::MissingWorker=>Some(r::Answer::MissingWorker),
            Self::Finished=>Some(r::Answer::Finished),Self::End=>Some(r::Answer::Bytes(seq![],true)),Self::Delegate=>None}
    }
}
pub open spec fn bytes(x:Option<&[u8]>)->Option<Seq<u8>> { match x {Some(b)=>Some(b@),None=>None} }
pub open spec fn memory(state:&[Socket])->ideal::Memory {
    ideal::Memory{cursors:state@.map(|_:int,v:Socket|r::Cursor{phase:v.phase as nat,offset:v.offset as nat}),
        seen:state@.map(|_:int,v:Socket|(bytes(v.request),bytes(v.response))),..ideal::empty()}
}
pub fn answer(state:&[Socket],address:usize,budget:usize)->(out:Local)
    ensures out.answer()==reader::known(memory(state),r::Read{address:address as nat,budget:budget as nat}),
{
    if budget==0 {return Local::ZeroBudget;}
    if address>=state.len(){return Local::MissingWorker;}
    let socket=&state[address];
    if socket.phase>=5 {return Local::Finished;}
    let prefix=match socket.phase {3=>socket.request,4=>socket.response,_=>None};
    if let Some(p)=prefix{
        if p.len()>=4 && p.len()==socket.offset{
            let word=((p[0] as u32)<<24) | ((p[1] as u32)<<16) | ((p[2] as u32)<<8) | p[3] as u32;
            assert(word as int==confined_boundary::offer::word(p@,0)) by {
                let n0=p[0];let n1=p[1];let n2=p[2];let n3=p[3];
                assert(((n0 as u32)<<24 | (n1 as u32)<<16 | (n2 as u32)<<8 | n3 as u32) ==
                    n0 as u32*16777216+n1 as u32*65536+n2 as u32*256+n3 as u32) by(bit_vector);
            }
            if p.len()-4==word as usize {return Local::End;}
        }
    }
    Local::Delegate
}
}
