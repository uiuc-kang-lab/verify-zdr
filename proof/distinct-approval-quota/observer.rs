// The adversary runs its own bounded client with the fixed public verifier.
use alloc::vec::Vec;
use vstd::prelude::*;
use crate::{binding_monitor as mon, nitro_client::{Attested, Authority, Initiator}, policy,
    receipt_gate::Epoch, same_digest, setup};

verus! {

pub type Nonce = [u8;32];

pub open spec fn keys<X>(xs: Seq<X>, mark: spec_fn(X)->Option<Nonce>) -> Set<Nonce>
    decreases xs.len(),
{
    if xs.len()==0 { Set::empty() } else {
        let earlier=keys(xs.drop_last(),mark);
        match mark(xs.last()) {Some(x)=>earlier.insert(x), None=>earlier}
    }
}

pub proof fn marked<X>(xs:Seq<X>, m:spec_fn(X)->Option<Nonce>, i:int)
    requires 0<=i<xs.len(), m(xs[i]) is Some,
    ensures keys(xs,m).contains(m(xs[i]).unwrap()),
    decreases xs.len(),
{
    if i<xs.len()-1 {assert(xs.drop_last()[i]==xs[i]); marked(xs.drop_last(),m,i);}
}

pub open spec fn approved(t:setup::Trial)->Option<Nonce>{
    if t.approval is Some {Some(t.nonce)} else {None}
}

pub struct Observer { seen:Vec<Nonce> }
impl Observer {
    pub closed spec fn history(&self)->Set<Nonce>{self.seen@.to_set()}
    pub closed spec fn valid(&self)->bool{self.seen@.no_duplicates()}

    pub fn new()->(w:Self) ensures w.valid(), w.history()==Set::<Nonce>::empty() {
        let w=Self{seen:Vec::new()};
        proof{w.seen@.to_set_ensures(); assert(w.history() =~= Set::empty());}
        w
    }

    pub fn record(&mut self,nonce:&Nonce,passed:bool)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).history()==
            (if passed {old(self).history().insert(*nonce)} else {old(self).history()}),
    {
        if !passed {return;}
        let mut i=0;
        while i<self.seen.len()
            invariant i<=self.seen.len(), self.seen@==old(self).seen@, self.valid(),
                forall|j:int|0<=j<i ==> self.seen@[j]!=*nonce,
            decreases self.seen.len()-i,
        {
            if same_digest(&self.seen[i],nonce) {
                proof{
                    assert(self.seen@[i as int] =~= *nonce);
                    self.seen@.to_set_ensures();
                    assert(self.history().insert(*nonce) =~= self.history());
                }
                return;
            }
            i+=1;
        }
        proof{
            assert(!self.seen@.contains(*nonce));
            self.seen@.lemma_push_to_set_commute(*nonce);
        }
        self.seen.push(*nonce);
    }

    pub fn over(&self,limit:usize)->(bit:bool)
        requires self.valid(),
        ensures bit==(self.history().len()>limit),
    {
        proof{self.seen@.unique_seq_to_set();}
        self.seen.len()>limit
    }

    pub fn observe<A:Authority,N:Initiator>(&mut self,p:&mut Attested<A,N>, expected:policy::Policy,
        nonce:&Nonce,offer:&[u8],limit:usize,Ghost(epochs):Ghost<Seq<Epoch>>,
        Ghost(archive):Ghost<mon::Archive>,Ghost(previous):Ghost<Seq<setup::Trial>>)->(out:(bool,Ghost<setup::Trial>))
        requires old(self).valid(), old(self).history()==keys(previous,|t:setup::Trial|approved(t)),
        ensures final(self).valid(), out.1@.nonce==*nonce, out.1@.offer==offer@,
            setup::valid::<A,N>(out.1@),
            final(self).history()==keys(previous.push(out.1@),|t:setup::Trial|approved(t)),
            out.0==(final(self).history().len()>limit),
            final(self).history()==(if out.1@.approval is Some {old(self).history().insert(*nonce)}
                else {old(self).history()}),
    {
        let (passed,trial)=setup::test_offer(p,expected,nonce,offer,Ghost(epochs),Ghost(archive));
        self.record(nonce,passed);
        proof{assert(previous.push(trial@).drop_last() =~= previous);}
        (self.over(limit),trial)
    }
}
}
