//! Deterministic finite input; writes and flushes succeed and are independently observed.
use vstd::prelude::*;
use confined_boundary::effects::Io;
#[cfg(verus_keep_ghost)] use confined_boundary::effects::{Call,Calls};
verus! {
pub struct Finite { data:Vec<u8>, position:usize, writes:Vec<u8>,calls:Ghost<Calls> }
impl Finite {
    pub closed spec fn cut(&self)->int {
        if self.position<=self.data.len(){self.position as int}else{self.data.len() as int}
    }
    pub closed spec fn remaining(&self)->Seq<u8>{ self.data@.skip(self.cut()) }
    pub fn new(data:Vec<u8>)->(s:Self)
        ensures s.remaining()==data@,s.received().len()==0,s.observed().len()==0,s.log().len()==0,
    { let s=Self{data,position:0,writes:Vec::new(),calls:Ghost(Seq::empty())};proof {assert(s.remaining() =~= s.data@);}s }

    pub fn read_exact(&mut self,dest:&mut[u8])->(full:bool)
        ensures final(dest).len()==old(dest).len(),final(self).observed()==old(self).observed(),
            full==(old(dest).len()<=old(self).remaining().len()),
            final(self).log()==old(self).log().push(Call::Read(old(dest).len() as nat,final(self).received().skip(old(self).received().len() as int),full)),
            ({
                let n=if full{old(dest).len() as int}else{old(self).remaining().len() as int};
                &&& final(self).received()==old(self).received()+old(self).remaining().take(n)
                &&& final(dest)@.take(n)==old(self).remaining().take(n)
                &&& final(self).remaining()==old(self).remaining().skip(n)
            }),
    {
        let start=self.position.min(self.data.len());
        let n=(self.data.len()-start).min(dest.len());
        let end=start+n;
        dest[..n].copy_from_slice(&self.data[start..end]);
        self.position=end;
        proof {
            assert(self.received() =~= old(self).received()+old(self).remaining().take(n as int));
            assert(dest@.take(n as int) =~= old(self).remaining().take(n as int));
            assert(self.remaining() =~= old(self).remaining().skip(n as int));
        }
        proof {self.calls=Ghost(self.calls@.push(Call::Read(dest.len() as nat,self.received().skip(old(self).received().len() as int),n==dest.len())));}
        n==dest.len()
    }
}
impl Io for Finite {
    #[verifier::prophetic] open spec fn site(&self,_anchor:&Self)->bool{true}
    closed spec fn log(&self)->Calls{self.calls@}
    closed spec fn observed(&self)->Seq<u8>{self.writes@}
    closed spec fn received(&self)->Seq<u8>{self.data@.take(self.cut())}
    fn read_exact(&mut self,dest:&mut[u8])->(full:bool) {
        let full=Finite::read_exact(self,dest);
        proof {
            let n=if full{dest.len() as int}else{old(self).remaining().len() as int};
            assert(self.received()==old(self).received()+dest@.take(n));
        }
        full
    }
    fn write_all(&mut self,bytes:&[u8])->(full:bool) {
        self.writes.extend_from_slice(bytes);
        proof {
            assert(bytes@.take(bytes.len() as int) =~= bytes@);
            assert(self.observed().skip(old(self).observed().len() as int) =~= bytes@);
            self.calls=Ghost(self.calls@.push(Call::Write(bytes@,bytes@,true)));
        }
        true
    }
    fn flush(&mut self)->(ok:bool){proof{self.calls=Ghost(self.calls@.push(Call::Flush(true)));}true}
}
}
