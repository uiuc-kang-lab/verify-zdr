//! Checked handshake sequencing over individual Noise library operations.
//! The primitive contract links every key/prologue and role to the resulting
//! transport. Noise's DH/AEAD/transcript implementation remains trusted.
use vstd::prelude::*;
use crate::composition::{Failure, Transport};
verus! {
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Session { pub key: [u8;32], pub binding: [u8;32] }
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Endpoint { Client, Server }

pub trait Crypto {
    type Transport: Transport;
    spec fn session(&self) -> Session;
    spec fn endpoint(&self) -> Endpoint;
    spec fn stage(&self) -> nat;
    spec fn transcript(&self) -> Seq<Seq<u8>>;
    spec fn accepts(&self, message:Seq<u8>) -> bool;
    spec fn payload_length(&self, message:Seq<u8>) -> nat;
    spec fn emits(&self, message:Seq<u8>) -> bool;
    fn read(&mut self, message:&[u8]) -> (result:Result<usize,Failure>)
        requires old(self).endpoint() == Endpoint::Client && old(self).stage() == 1
            || old(self).endpoint() == Endpoint::Server && old(self).stage() == 0,
        ensures final(self).session() == old(self).session(), final(self).endpoint() == old(self).endpoint(),
            match result { Ok(n) => n <= 1 && final(self).stage() == old(self).stage()+1
                && old(self).accepts(message@) && old(self).payload_length(message@)==n
                && final(self).transcript()==old(self).transcript().push(message@), Err(_) => true },
    ;
    fn write_empty(&mut self, message:&mut [u8;48]) -> (result:Result<usize,Failure>)
        requires old(self).endpoint() == Endpoint::Client && old(self).stage() == 0
            || old(self).endpoint() == Endpoint::Server && old(self).stage() == 1,
        ensures final(self).session() == old(self).session(), final(self).endpoint() == old(self).endpoint(),
            match result { Ok(n) => n <= 48 && final(self).stage() == old(self).stage()+1
                && old(self).emits(final(message)@.subrange(0,n as int))
                && final(self).transcript()==old(self).transcript().push(final(message)@.subrange(0,n as int)), Err(_) => true },
    ;
    fn into_transport(self) -> (result:Option<Self::Transport>)
        requires self.stage() == 2,
        ensures match result { Some(t) => t.session() == self.session() && t.endpoint() == self.endpoint()
            && t.transcript()==self.transcript() && t.sent()==Seq::<Seq<u8>>::empty() && t.received()==Seq::<Seq<u8>>::empty(), None => true },
    ;
}

pub fn initiate<H:Crypto>(mut state:H, first:&mut [u8;48]) -> (result:Option<H>)
    requires state.endpoint() == Endpoint::Client, state.stage() == 0,
    ensures match result { Some(h) => h.session() == state.session()
        && h.endpoint() == Endpoint::Client && h.stage() == 1 && state.emits(final(first)@)
        && h.transcript()==state.transcript().push(final(first)@), None => true },
{
    match state.write_empty(first) { Ok(48) => { proof { assert(first@.subrange(0,48) =~= first@); } Some(state) }, _ => None }
}

pub fn finish_client<H:Crypto>(mut state:H, second:&[u8]) -> (result:Option<H::Transport>)
    requires state.endpoint() == Endpoint::Client, state.stage() == 1,
    ensures match result { Some(t) => t.session() == state.session()
        && t.endpoint() == Endpoint::Client && state.accepts(second@)
        && second@.len()==48 && state.payload_length(second@)==0 && t.transcript()==state.transcript().push(second@)
        && t.sent()==Seq::<Seq<u8>>::empty() && t.received()==Seq::<Seq<u8>>::empty(), None => true },
{
    if second.len() != 48 { return None; }
    match state.read(second) { Ok(0) => state.into_transport(), _ => None }
}

pub fn finish_server<H:Crypto>(mut state:H, first:&[u8], second:&mut [u8;48]) -> (result:Option<H::Transport>)
    requires state.endpoint() == Endpoint::Server, state.stage() == 0,
    ensures match result { Some(t) => t.session() == state.session()
        && t.endpoint() == Endpoint::Server && state.accepts(first@)
        && first@.len()==48 && state.payload_length(first@)==0 && t.transcript()==state.transcript().push(first@).push(final(second)@)
        && t.sent()==Seq::<Seq<u8>>::empty() && t.received()==Seq::<Seq<u8>>::empty(), None => true },
{
    if first.len() != 48 { return None; }
    match state.read(first) { Ok(0) => {}, _ => return None }
    match state.write_empty(second) { Ok(48) => { proof { assert(second@.subrange(0,48) =~= second@); } state.into_transport() }, _ => None }
}

/// Matching session identity is a necessary condition for the Noise transport
/// agreement premise. It does not by itself assert successful peer authentication.
pub open spec fn matching<C:Transport,S:Transport>(client:C,server:S)->bool {
    client.endpoint()==Endpoint::Client && server.endpoint()==Endpoint::Server
        && client.session()==server.session() && client.transcript()==server.transcript()
}
}
