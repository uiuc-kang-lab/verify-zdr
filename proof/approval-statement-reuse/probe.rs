use alloc::vec::Vec;
use vstd::prelude::*;
use crate::{binding_game as game,binding_monitor::{Archive,Query,Raw},extraction::{self,Report},
    nitro_client::{Attested,Authority,Initiator},observer::{self,Observer},policy,receipt_gate::Epoch,same_digest,setup};

verus! {

// A submission records the arguments the reduction emits. No game reply is
// used to decide whether the client approved or whether to continue.
pub trait Port {
    spec fn calls(&self)->Seq<game::Call>;
    fn verify(&mut self,key:&[u8],message:&[u8],signature:&[u8])
        ensures final(self).calls()==old(self).calls().push(game::Call::Submit(Query::Verify(
            Raw{leaf:key@,input:message@,signature:signature@})));
    fn compare(&mut self,left:&[u8;161],right:&[u8;161])
        ensures final(self).calls()==old(self).calls().push(game::Call::Submit(Query::Compare(left@,right@)));
}

pub enum Submission{
    Leaf(Vec<u8>), Sign(Vec<u8>,Vec<u8>), Check(Vec<u8>,Vec<u8>,Vec<u8>), Pair([u8;161],[u8;161]),
}
impl Submission{
    pub open spec fn call(&self)->game::Call{
        match self{
            Self::Leaf(k)=>game::Call::Leaf(k@), Self::Sign(k,m)=>game::Call::Sign(k@,m@),
            Self::Check(k,m,s)=>game::Call::Submit(Query::Verify(Raw{leaf:k@,input:m@,signature:s@})),
            Self::Pair(a,b)=>game::Call::Submit(Query::Compare(a@,b@)),
        }
    }
}
fn copy(b:&[u8])->(out:Vec<u8>) ensures out@==b@,{let mut out=Vec::new();out.extend_from_slice(b);out}

pub struct Journal{items:Vec<Submission>}
impl Journal{
    pub fn new()->(j:Self) ensures j.calls().len()==0,{Self{items:Vec::new()}}
    fn append(&mut self,one:Submission) ensures final(self).calls()==old(self).calls().push(one.call()),{
        self.items.push(one);proof{assert(self.calls() =~= old(self).calls().push(one.call()));}
    }
    pub fn enrollment(&mut self,k:&[u8]) ensures final(self).calls()==old(self).calls().push(game::Call::Leaf(k@)),
    {self.append(Submission::Leaf(copy(k)));}
    pub fn signing(&mut self,k:&[u8],m:&[u8]) ensures final(self).calls()==old(self).calls().push(game::Call::Sign(k@,m@)),
    {self.append(Submission::Sign(copy(k),copy(m)));}
    pub fn emitted(&self)->(rows:&[Submission]) ensures self.calls()==rows@.map(|_,e:Submission|e.call()),
    {&self.items}
}
impl Port for Journal{
    closed spec fn calls(&self)->Seq<game::Call>{self.items@.map(|_,e:Submission|e.call())}
    fn verify(&mut self,k:&[u8],m:&[u8],s:&[u8]){self.append(Submission::Check(copy(k),copy(m),copy(s)));}
    fn compare(&mut self,l:&[u8;161],r:&[u8;161]){self.append(Submission::Pair(*l,*r));}
}

pub struct Entry{pub report:Report,pub trial:Ghost<setup::Trial>,pub position:Ghost<int>}
pub struct Pair{pub left:[u8;161],pub right:[u8;161],pub position:Ghost<int>}
pub open spec fn clean(rows:Seq<Entry>)->bool{
    forall|i:int,j:int|0<=i<j<rows.len() && rows[i].report.digest==rows[j].report.digest
        ==> rows[i].report.nonce==rows[j].report.nonce
}
pub open spec fn nonces(rows:Seq<Entry>)->Set<[u8;32]>{
    observer::keys(rows,|a:Entry|Some(a.report.nonce))
}
pub open spec fn associated<A:Authority,N:Initiator>(rows:Seq<Entry>,pair:Option<Pair>,calls:Seq<game::Call>)->bool{
    &&& forall|i:int| 0<=i<rows.len() ==> {
        let e=#[trigger] rows[i]; let j=e.position@;
        &&& e.report.sound::<A,N>(e.trial@) && 0<=j<calls.len()
        &&& calls[j]==game::Call::Submit(Query::Verify(e.report.raw()))
    }
    &&& match pair {
        None=>clean(rows),
        Some(p)=>0<=p.position@<calls.len() && calls[p.position@]==game::Call::Submit(Query::Compare(p.left@,p.right@))
            && p.left@!=p.right@ && N::digest(p.left@)==N::digest(p.right@),
    }
}

pub fn find(rows:&[Entry],r:&Report)->(pos:Option<usize>)
    ensures match pos{
        Some(i)=>i<rows.len() && rows@[i as int].report.digest==r.digest && rows@[i as int].report.nonce!=r.nonce,
        None=>forall|i:int|0<=i<rows.len() && (#[trigger]rows@[i]).report.digest==r.digest ==> rows@[i].report.nonce==r.nonce,
    },
{
    let mut i=0usize;
    while i<rows.len() invariant i<=rows.len(),
        forall|j:int|0<=j<i && (#[trigger]rows@[j]).report.digest==r.digest ==> rows@[j].report.nonce==r.nonce,
        decreases rows.len()-i,
    {
        let h=&rows[i].report;
        if same_digest(&h.digest,&r.digest) && !same_digest(&h.nonce,&r.nonce) {
            proof{assert(h.digest =~= r.digest);}return Some(i);
        }
        proof{if h.digest==r.digest{assert(h.nonce =~= r.nonce);}}
        i+=1;
    }
    None
}

pub struct Probe{counter:Observer,rows:Vec<Entry>,alarm:Option<Pair>}
impl Probe{
    pub closed spec fn entries(&self)->Seq<Entry>{self.rows@}
    pub closed spec fn pair(&self)->Option<Pair>{self.alarm}
    pub open spec fn ready<A:Authority,N:Initiator>(&self,calls:Seq<game::Call>)->bool{
        associated::<A,N>(self.entries(),self.pair(),calls) && self.counted()
    }
    pub closed spec fn counted(&self)->bool {self.counter.valid() && self.counter.history()==nonces(self.rows@)}
    pub fn new<A:Authority,N:Initiator>(Ghost(log):Ghost<Seq<game::Call>>)->(p:Self)
        ensures p.ready::<A,N>(log),p.entries().len()==0,p.pair() is None,
    {Self{counter:Observer::new(),rows:Vec::new(),alarm:None}}

    pub fn observe<A:Authority,N:Initiator,G:Port>(&mut self,g:&mut G,verifier:&mut Attested<A,N>,
        expected:policy::Policy,nonce:&[u8;32],wire:&[u8],limit:usize,
        Ghost(epochs):Ghost<Seq<Epoch>>,Ghost(archive):Ghost<Archive>,Ghost(previous):Ghost<Seq<setup::Trial>>)
        ->(out:(bool,Ghost<setup::Trial>))
        requires old(self).ready::<A,N>(old(g).calls()),
            nonces(old(self).entries())==observer::keys(previous,|t:setup::Trial|observer::approved(t)),
        ensures final(self).ready::<A,N>(final(g).calls()),
            out.0==(nonces(final(self).entries()).len()>limit),
            out.0==(observer::keys(previous.push(out.1@),|t:setup::Trial|observer::approved(t)).len()>limit),
            setup::valid::<A,N>(out.1@),out.1@.nonce==*nonce,out.1@.offer==wire@,
            final(self).entries().len()==old(self).entries().len()+if out.1@.approval is Some{1int}else{0int},
            final(g).calls().len()==old(g).calls().len()+(if out.1@.approval is Some{1int}else{0int})
                +(if old(self).pair() is None && final(self).pair() is Some{1int}else{0int}),
            old(self).pair() is Some ==> final(self).pair()==old(self).pair(),
    {
        let ghost before=self.rows@;let ghost log=g.calls();
        let (yes,trial)=setup::test_offer(verifier,expected,nonce,wire,Ghost(epochs),Ghost(archive));
        self.counter.record(nonce,yes);
        proof{assert(previous.push(trial@).drop_last() =~= previous);}
        if yes {
            let r=extraction::extract::<A,N>(wire,nonce,Ghost(trial@),Ghost(expected));
            g.verify(&r.key,&r.message,&r.signature);
            if self.alarm.is_none() {
                if let Some(i)=find(&self.rows,&r) {
                    let prev=&self.rows[i];
                    proof{
                        assert(before[i as int]==*prev);
                        assert(prev.report.sound::<A,N>(prev.trial@));
                        extraction::distinct_inputs::<A,N>(prev.report,r,prev.trial@,trial@);
                    }
                    let ghost where_now=g.calls().len() as int;
                    g.compare(&prev.report.preimage,&r.preimage);
                    self.alarm=Some(Pair{left:prev.report.preimage,right:r.preimage,position:Ghost(where_now)});
                }
            }
            self.rows.push(Entry{report:r,trial,position:Ghost(log.len() as int)});
            proof{
                assert(self.rows@.drop_last() =~= before);
                if self.alarm is None{
                    assert forall|i:int,j:int|0<=i<j<self.rows.len() && self.rows@[i].report.digest==self.rows@[j].report.digest
                        implies self.rows@[i].report.nonce==self.rows@[j].report.nonce by {
                        if j<before.len(){assert(self.rows@[j]==before[j]);}
                        assert(self.rows@[i]==before[i]);
                    }
                }
                assert forall|i:int|0<=i<self.rows.len() implies {
                    let e=#[trigger] self.rows@[i];let j=e.position@;
                    &&& e.report.sound::<A,N>(e.trial@) && 0<=j<g.calls().len()
                    &&& g.calls()[j]==game::Call::Submit(Query::Verify(e.report.raw()))
                } by {
                    if i<before.len(){assert(self.rows@[i]==before[i]);let k=before[i].position@;assert(g.calls()[k]==log[k]);}
                }
            }
        }
        (self.counter.over(limit),trial)
    }
}
}
