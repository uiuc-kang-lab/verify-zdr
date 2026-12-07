use alloc::vec::Vec;
use vstd::prelude::*;
use confined_boundary::{composition::Handler,effects::{Io,Hash},header::Monitor,nitro_client::Initiator,
    noise_nk::Primitives,stream::{Raw,Step}};
use crate::events::{self,Event};
use crate::{capture::{self as c,Fine,Op,Out},driver::Driver,joint::Address,tape};
verus! {
pub struct Row {pub address:Address,pub result:Step,pub bytes:Vec<u8>}
pub type Wire=(Address,Step,Seq<u8>);
pub open spec fn public(r:Row)->Wire{(r.address,r.result,r.bytes@)}
pub open spec fn from(f:Fine)->Wire{(f.address,f.returned.result,f.returned.accepted)}
pub open spec fn view(rows:Seq<Row>)->Seq<Wire>{rows.map(|_:int,r:Row|public(r))}
pub open spec fn intended(f:Seq<Fine>)->Seq<Wire>{f.map(|_:int,x:Fine|from(x))}
pub open spec fn bytes(rows:Seq<Wire>,at:Address)->Seq<u8> decreases rows.len(){
    if rows.len()==0{Seq::empty()}else{
        let r=rows.last();let older=bytes(rows.drop_last(),at);
        if r.0==at{older+r.2}else{older}
    }
}
// No protected owner, prospective demand, future header byte, signal or model
// result appears in Wire. A private recipient uses the separate private_cut.
pub struct Journal<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor,D:Hash>{
    driver:Driver<P,N,H,I,S,M,D>,rows:Vec<Row>,trace:Ghost<Seq<Event>>,
}
impl<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor,D:Hash> Journal<P,N,H,I,S,M,D>{
    pub closed spec fn source(&self)->Driver<P,N,H,I,S,M,D>{self.driver}
    pub closed spec fn word(&self)->Seq<Wire>{view(self.rows@)}
    pub closed spec fn trace(&self)->Seq<Event>{self.trace@}
    pub open spec fn valid(&self)->bool{
        self.source().valid() && crate::ownership::valid(self.source().ledger().fine(),crate::ownership::ids(self.source().lanes())) && self.word()==intended(self.source().ledger().fine())
            && self.word()==events::transfers(self.trace()) && self.source().ledger().history()==events::rounds(self.trace())
    }
    pub fn start(driver:Driver<P,N,H,I,S,M,D>)->(j:Self)
        requires driver.valid(),driver.ledger().fine().len()==0,driver.ledger().history().len()==0,
        ensures j.valid(),j.source()==driver,j.word().len()==0,
    {let rows=Vec::new();proof{assert(view(rows@) =~= intended(driver.ledger().fine()));
        assert(driver.ledger().history() =~= Seq::empty());
        assert(events::rounds(Seq::empty()) =~= driver.ledger().history());
        assert(events::transfers(Seq::empty()) =~= view(rows@));}Self{driver,rows,trace:Ghost(Seq::empty())}}
    pub fn raw(&mut self,at:Address)->(step:Option<Step>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).source().ledger().history()==old(self).source().ledger().history(),
            match step{
                None=>final(self).word()==old(self).word() && final(self).trace()==old(self).trace(),
                Some(k)=>{let f=final(self).source().ledger().fine().last();
                    &&& f.address==at && f.returned.result==k
                    &&& final(self).trace()==old(self).trace().push(Event::Returned((at,k,f.returned.accepted)))
                    &&& final(self).word()==old(self).word().push((at,k,f.returned.accepted))
                    &&& bytes(final(self).word(),at)==bytes(old(self).word(),at)+f.returned.accepted
                    &&& forall|foreign:Address| foreign!=at ==> #[trigger] bytes(final(self).word(),foreign)==bytes(old(self).word(),foreign)
                },
            },
    {
        let ghost before=self.trace@;
        let out=self.driver.returned(at);
        match out{
            None=>None,
            Some((k,v))=>{
                self.rows.push(Row{address:at,result:k,bytes:v});
                proof{
                    let f=self.source().ledger().fine();let r=self.rows@;
                    let e=Event::Returned(public(r.last()));events::extended(before,e);
                    self.trace=Ghost(before.push(e));
                    assert(f.drop_last()==old(self).source().ledger().fine());
                    let p=f.drop_last();assert(p.push(f.last()) =~= f);
                    crate::ownership::push(p,f.last(),crate::ownership::ids(self.source().lanes()));
                    assert(view(r).drop_last() =~= old(self).word());
                    assert(intended(f).drop_last() =~= intended(old(self).source().ledger().fine()));
                    assert(from(f.last())==public(r.last()));
                    assert(view(r).last()==intended(f).last());
                    let n=r.len();
                    assert forall|i:int| 0<=i<n implies (#[trigger] view(r)[i])==intended(f)[i] by{
                        if i<n-1{assert(view(r).drop_last()[i]==view(r)[i]);
                            assert(intended(f).drop_last()[i]==intended(f)[i]);}
                    }
                    assert(view(r) =~= intended(f));
                    assert(view(r) =~= old(self).word().push(view(r).last()));
                }
                Some(k)
            },
        }
    }
    pub fn control(&mut self,at:Address,op:Op,signal:&[u8])->(r:Out)
        requires old(self).valid(),!(op is Raw),
        ensures final(self).valid(),final(self).word()==old(self).word(),
            matches!(r,Out::Installed|Out::Stopped|Out::Delivered(_)) ==>
                final(self).trace()==old(self).trace().push(Event::Settled(final(self).source().ledger().history().last())),
            matches!(r,Out::Quiet|Out::Incomplete) ==> final(self).trace()==old(self).trace(),
            r is Stopped ==> final(self).source().ledger().history().last().private.len()==0
                 && final(self).source().ledger().history().last().public.client.len()==0 && final(self).source().ledger().history().last().public.server.len()==0,
            r is Installed ==> final(self).source().ledger().history().last().public.client==bytes(old(self).word(),at),
            r is Installed ==> final(self).source().ledger().history().last().public.client==
                crate::returned_journal::accepted(c::local(old(self).source().ledger().fine(),
                    at,old(self).source().lanes()[at.0 as int].owner())),
            r is Delivered ==> final(self).source().ledger().history().last().private==seq![
                crate::joint::PrivateReply{address:at,reply:crate::joint::Reply::Record(r->Delivered_0@)}],
    {
        let ghost s=self.trace@;let ghost b=self.source().ledger();let ghost names=crate::ownership::ids(self.source().lanes());
        let v=self.driver.run(at,op,signal);
        proof{if v is Installed{crate::ownership::addressed(b.fine(),at,names);}
        if matches!(v,Out::Installed|Out::Delivered(_)|Out::Stopped){
            let h=self.driver.ledger().history();let e=Event::Settled(h.last());
            assert(h.drop_last().push(h.last()) =~= h);
            events::extended(s,e);self.trace=Ghost(s.push(e));
        }}
        v
    }
    pub fn transfer_rows(&self)->(r:&[Row]) ensures view(r@)==self.word(),{self.rows.as_slice()}
    pub fn wire_prefix(&self,at:Address,k:usize)->(r:Option<Vec<u8>>)
        requires k<=4,
        ensures match r{Some(v)=>crate::from_original::latch(bytes(self.word(),at),k as int)==Some(v@),
            None=>crate::from_original::latch(bytes(self.word(),at),k as int).is_none()},
    {crate::observed::latch(self.rows.as_slice(),at,k)}
    pub fn whole_cut(&self)->(r:Option<bool>)
        requires self.valid(),
        ensures r==if !self.source().ready_cut(){None}else{Some(tape::vote(self.source().ledger().history(),
            self.source().ledger().target(),self.source().ledger().status()))},
    {self.driver.observed()}
    pub fn private_status(&self)->(r:Option<bool>)
        requires self.valid(),
        ensures ({let b=self.source().ledger();
            r==if (b.failure() matches Some(c::Failure::Finish(_))) && !tape::vote(b.history(),b.target(),b.status()){None}else{Some(tape::vote(b.history(),b.target(),b.status()))}}),
    {self.driver.private_cut()}
}
}
