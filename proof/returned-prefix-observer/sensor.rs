// The original Monitor calls this listener before the raw call and after its
// return. The issue observation contains only the owner and remaining demand.
use alloc::vec::Vec;
use vstd::prelude::*;
use confined_boundary::{header::{Monitor,TransferEvent},stream::Step};
use crate::joint::Address;
verus! {
#[derive(Clone,Copy)]
pub enum Notice {Issue(usize,usize),Return(usize,Step)}
pub open spec fn source(n:Notice)->TransferEvent{
    match n{Notice::Issue(id,d)=>TransferEvent::Issue(id,d),Notice::Return(id,k)=>TransferEvent::Return(id,k)}
}
pub trait Listener{
    spec fn word(&self)->Seq<(Address,Notice)>;
    fn observe(&mut self,at:Address,n:Notice)
        ensures final(self).word()==old(self).word().push((at,n));
}
pub struct Recorder{rows:Vec<(Address,Notice)>}
impl Recorder {
    pub fn empty()->(b:Self) ensures b.word().len()==0,{Self{rows:Vec::new()}}
    pub fn rows(&self)->(r:&[(Address,Notice)]) ensures r@==self.word(),{self.rows.as_slice()}
}
impl Listener for Recorder {
    closed spec fn word(&self)->Seq<(Address,Notice)>{self.rows@}
    fn observe(&mut self,at:Address,n:Notice){self.rows.push((at,n));}
}
pub struct Sensor<L:Listener>{at:Address,listener:L,log:Ghost<Seq<TransferEvent>>}
impl<L:Listener> Sensor<L>{
    pub fn new(at:Address,listener:L)->(s:Self)
        ensures s.address()==at,s.sink()==listener,s.events().len()==0,
    {Self{at,listener,log:Ghost(Seq::empty())}}
    pub closed spec fn address(&self)->Address{self.at}
    pub closed spec fn sink(&self)->L{self.listener}
    pub fn sink_ref(&self)->(s:&L) ensures *s==self.sink(),{&self.listener}
    pub fn emit(&mut self,n:Notice)
        ensures final(self).events()==old(self).events().push(source(n)), final(self).address()==old(self).address(),
                final(self).sink().word()==old(self).sink().word().push((old(self).address(),n)),
    {
        self.listener.observe(self.at,n);
        self.log=Ghost(self.log@.push(source(n)));
    }
}
impl<L:Listener> Monitor for Sensor<L>{
    closed spec fn events(&self)->Seq<TransferEvent>{self.log@}
    fn issue(&mut self,owner:usize,n:usize){self.emit(Notice::Issue(owner,n));}
    fn returned(&mut self,owner:usize,step:Step){self.emit(Notice::Return(owner,step));}
}
pub open spec fn pending(rows:Seq<(Address,Notice)>,at:Address,id:usize)->Option<usize>
    decreases rows.len(),
{
    if rows.len()==0{None}else{let r=rows.last();
        match r.1{Notice::Issue(o,d) if r.0==at && o==id=>Some(d),Notice::Return(o,_) if r.0==at && o==id=>None,
            _=>pending(rows.drop_last(),at,id)}
    }
}
pub fn issued(rows:&[(Address,Notice)],at:Address,id:usize)->(d:Option<usize>)
    ensures d==pending(rows@,at,id),
{
    let mut i=rows.len();assert(rows@.take(i as int) =~= rows@);
    while i>0
        invariant i<=rows.len(),pending(rows@.take(i as int),at,id)==pending(rows@,at,id),
        decreases i,
    {
        let r=&rows[i-1];
        proof{assert(rows@.take(i as int).last()==rows@[i-1]);
             assert(rows@.take(i as int).drop_last() =~= rows@.take(i-1));}
        if r.0.0==at.0 && r.0.1==at.1 {
            match r.1{Notice::Issue(o,n) if o==id=>return Some(n),Notice::Return(o,_) if o==id=>return None,_=>{}}
        }
        i-=1;
    }
    None
}
pub proof fn issue_cut(rows:Seq<(Address,Notice)>,at:Address,id:usize,d:usize,foreign:Address,k:Step)
    requires foreign!=at,
    ensures pending(rows.push((at,Notice::Issue(id,d))),at,id)==Some(d),
        pending(rows.push((at,Notice::Issue(id,d))).push((foreign,Notice::Return(id,k))),at,id)==Some(d),
        pending(rows.push((at,Notice::Issue(id,d))).push((at,Notice::Return(id,k))),at,id)==None,
{
    let p=rows.push((at,Notice::Issue(id,d)));assert(p.drop_last() =~= rows);
    assert(p.push((foreign,Notice::Return(id,k))).drop_last() =~= p);
}
}
