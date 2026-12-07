//! Checked one-request Noise nonce budget. Each direction may invoke its
//! primitive once, at counter zero. Any failed or repeated operation burns the
//! whole budget. No reset, Clone, transport extraction or counter setter exists.
//! Cross-session key freshness, directional key separation and exclusion of
//! memory rollback are cryptographic/platform premises, not consequences of a
//! deterministic counter. In particular this does not prove random uniqueness.
use vstd::prelude::*;
use crate::composition::{Transport,Failure};
#[cfg(verus_keep_ghost)]
use crate::handshake::{Session,Endpoint};

verus! {
pub trait Nonces:Transport {
    spec fn send_counter(&self)->u64;
    spec fn receive_counter(&self)->u64;
    fn sending_nonce(&self)->(n:u64) ensures n==self.send_counter();
    fn receiving_nonce(&self)->(n:u64) ensures n==self.receive_counter();
    spec fn open_calls(&self)->nat;
    spec fn seal_calls(&self)->nat;
    fn decrypt(&mut self,ciphertext:&[u8],plaintext:&mut[u8])->(result:Result<usize,Failure>)
        ensures final(self).session()==old(self).session(),final(self).endpoint()==old(self).endpoint(),
            final(self).transcript()==old(self).transcript(),final(plaintext).len()==old(plaintext).len(),
            final(self).sent()==old(self).sent(),
            final(self).open_calls()==old(self).open_calls()+1,final(self).seal_calls()==old(self).seal_calls(),
            forall|c:Seq<u8>,p:Seq<u8>| final(self).outgoing(c,p)==old(self).outgoing(c,p),
            match result {Ok(n)=>n<=final(plaintext).len()
                && old(self).incoming(ciphertext@)==Some(final(plaintext)@.take(n as int))
                && final(self).received()==old(self).received().push(final(plaintext)@.take(n as int)),
                Err(_)=>final(self).received()==old(self).received()},
    ;
    fn encrypt(&mut self,plaintext:&[u8],ciphertext:&mut[u8])->(result:Result<usize,Failure>)
        ensures final(self).session()==old(self).session(),final(self).endpoint()==old(self).endpoint(),
            final(self).transcript()==old(self).transcript(),final(ciphertext).len()==old(ciphertext).len(),
            final(self).received()==old(self).received(),
            final(self).seal_calls()==old(self).seal_calls()+1,final(self).open_calls()==old(self).open_calls(),
            match result {Ok(n)=>n<=final(ciphertext).len()
                && old(self).outgoing(final(ciphertext)@.take(n as int),plaintext@)
                && final(self).sent()==old(self).sent().push(plaintext@),
                Err(_)=>final(self).sent()==old(self).sent()},
    ;
}

pub struct Budget { sent:bool,received:bool,failed:bool }
impl Budget {
    pub closed spec fn send_used(&self)->bool { self.sent }
    pub closed spec fn receive_used(&self)->bool { self.received }
    pub closed spec fn terminal(&self)->bool { self.failed }
    pub fn new()->(b:Self)
        ensures !b.send_used() && !b.receive_used() && !b.terminal(),
    { Self {sent:false,received:false,failed:false} }
    pub fn take_send(&mut self,observed:u64)->(accepted:bool)
        ensures accepted==(!old(self).send_used() && !old(self).terminal() && observed==0),
            final(self).send_used(),final(self).receive_used()==old(self).receive_used(),
            final(self).terminal()==(old(self).terminal() || !accepted),
    {
        let accepted=!self.sent && !self.failed && observed==0;
        self.sent=true;
        if !accepted { self.failed=true; }
        accepted
    }
    pub fn take_receive(&mut self,observed:u64)->(accepted:bool)
        ensures accepted==(!old(self).receive_used() && !old(self).terminal() && observed==0),
            final(self).receive_used(),final(self).send_used()==old(self).send_used(),
            final(self).terminal()==(old(self).terminal() || !accepted),
    {
        let accepted=!self.received && !self.failed && observed==0;
        self.received=true;
        if !accepted { self.failed=true; }
        accepted
    }
    pub fn fail(&mut self)
        ensures final(self).terminal(),final(self).send_used()==old(self).send_used(),
            final(self).receive_used()==old(self).receive_used(),
    { self.failed=true; }
}

/// The raw primitive is private and cannot be recovered or used to reset the
/// budget. The Snow adapter uses this wrapper as its actual Transport type.
pub struct Guarded<T:Nonces> { inner:T,budget:Budget }
impl<T:Nonces> Guarded<T> {
    pub closed spec fn raw(&self)->T { self.inner }
    pub closed spec fn budget(&self)->Budget { self.budget }
    pub fn new(inner:T)->(result:Option<Self>)
        ensures match result {Some(s)=>s.raw()==inner && !s.budget().send_used()
            && !s.budget().receive_used() && !s.budget().terminal()
            && inner.send_counter()==0 && inner.receive_counter()==0,None=>true},
    {
        if inner.sending_nonce()!=0 || inner.receiving_nonce()!=0 { return None; }
        Some(Self {inner,budget:Budget::new()})
    }

    pub fn open_once(&mut self,ciphertext:&[u8],plaintext:&mut[u8])->(result:Result<usize,Failure>)
        ensures final(self).session()==old(self).session(),final(self).endpoint()==old(self).endpoint(),
            final(self).transcript()==old(self).transcript(),final(plaintext).len()==old(plaintext).len(),
            final(self).sent()==old(self).sent(),
            forall|c:Seq<u8>,p:Seq<u8>| final(self).outgoing(c,p)==old(self).outgoing(c,p),
            final(self).budget().receive_used(),final(self).budget().send_used()==old(self).budget().send_used(),
            final(self).raw().seal_calls()==old(self).raw().seal_calls(),
            final(self).raw().open_calls()==old(self).raw().open_calls()+
                if !old(self).budget().receive_used() && !old(self).budget().terminal()
                    && old(self).raw().receive_counter()==0 {1nat} else {0nat},
            match result {Ok(n)=>n<=final(plaintext).len()
                && !old(self).budget().receive_used() && !old(self).budget().terminal()
                && old(self).raw().receive_counter()==0
                && old(self).incoming(ciphertext@)==Some(final(plaintext)@.take(n as int))
                && final(self).received()==old(self).received().push(final(plaintext)@.take(n as int)),
                Err(_)=>final(self).received()==old(self).received() && final(self).budget().terminal()},
    {
        if !self.budget.take_receive(self.inner.receiving_nonce()) { return Err(Failure::Crypto); }
        let result=self.inner.decrypt(ciphertext,plaintext);
        if result.is_err() { self.budget.fail(); }
        result
    }
    pub fn seal_once(&mut self,plaintext:&[u8],ciphertext:&mut[u8])->(result:Result<usize,Failure>)
        ensures final(self).session()==old(self).session(),final(self).endpoint()==old(self).endpoint(),
            final(self).transcript()==old(self).transcript(),final(ciphertext).len()==old(ciphertext).len(),
            final(self).received()==old(self).received(),
            final(self).budget().send_used(),final(self).budget().receive_used()==old(self).budget().receive_used(),
            final(self).raw().open_calls()==old(self).raw().open_calls(),
            final(self).raw().seal_calls()==old(self).raw().seal_calls()+
                if !old(self).budget().send_used() && !old(self).budget().terminal()
                    && old(self).raw().send_counter()==0 {1nat} else {0nat},
            match result {Ok(n)=>n<=final(ciphertext).len()
                && !old(self).budget().send_used() && !old(self).budget().terminal()
                && old(self).raw().send_counter()==0
                && old(self).outgoing(final(ciphertext)@.take(n as int),plaintext@)
                && final(self).sent()==old(self).sent().push(plaintext@),
                Err(_)=>final(self).sent()==old(self).sent() && final(self).budget().terminal()},
    {
        if !self.budget.take_send(self.inner.sending_nonce()) { return Err(Failure::Crypto); }
        let result=self.inner.encrypt(plaintext,ciphertext);
        if result.is_err() { self.budget.fail(); }
        result
    }
}
impl<T:Nonces> Transport for Guarded<T> {
    closed spec fn session(&self)->Session { self.inner.session() }
    closed spec fn endpoint(&self)->Endpoint { self.inner.endpoint() }
    closed spec fn transcript(&self)->Seq<Seq<u8>> { self.inner.transcript() }
    closed spec fn incoming(&self,c:Seq<u8>)->Option<Seq<u8>> { self.inner.incoming(c) }
    closed spec fn outgoing(&self,c:Seq<u8>,p:Seq<u8>)->bool { self.inner.outgoing(c,p) }
    closed spec fn received(&self)->Seq<Seq<u8>> { self.inner.received() }
    closed spec fn sent(&self)->Seq<Seq<u8>> { self.inner.sent() }
    fn open(&mut self,ciphertext:&[u8],plaintext:&mut[u8])->(result:Result<usize,Failure>) {
        self.open_once(ciphertext,plaintext)
    }
    fn seal(&mut self,plaintext:&[u8],ciphertext:&mut[u8])->(result:Result<usize,Failure>) {
        self.seal_once(plaintext,ciphertext)
    }
}
}
