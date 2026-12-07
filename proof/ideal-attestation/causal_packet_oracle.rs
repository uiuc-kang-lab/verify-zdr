// Finite test port for observing the probability calculation. DUMMY selects
// the oracle implementation. Both arms start with the same sampled state.
use super::{bytes, PacketOracle, PacketPort, Wire};
use super::arguments::Arguments;
use query_driver::{Address,Call,Input};
use vstd::prelude::*;

verus! {
pub struct Port<const DUMMY:bool> {
    state:u8,
    pub seen:Vec<(Call,Address,Arguments)>,
}
impl<const DUMMY:bool> Port<DUMMY> {
    pub fn new(state:u8)->(p:Self)
        ensures p.state()==state, p.invocations().len()==0,
    { Self {state, seen:Vec::new()} }
}
impl<const DUMMY:bool> PacketPort for Port<DUMMY> {
    type State=u8;
    closed spec fn state(&self)->u8 {self.state}
    closed spec fn invocations(&self)->Seq<Wire> {
        self.seen@.map(|_:int,r:(Call,Address,Arguments)| Wire {call:r.0,address:r.1,body:r.2.value()})
    }
    open spec fn game()->PacketOracle<u8,u64> {
        |s:u8,p:Wire,coin:u64| (s,match p.call.channel {
            Input::Start=>Some(seq![s ^ (coin as u8) ^ (DUMMY as u8)]),
            Input::Context=>Some(seq![s]),
            Input::Prologue=>None,
            _=>Some(seq![0u8]),
        })
    }
    fn invoke(&mut self,call:Call,address:Address,args:Arguments,coin:u64)->(out:Option<Vec<u8>>) {
        let ghost previous=self.invocations();
        let ghost packet=Wire {call,address,body:args.value()};
        self.seen.push((call,address,args));
        assert(self.invocations() =~= previous.push(packet));
        match call.channel {
            Input::Start=>Some(vec![self.state ^ (coin as u8) ^ (DUMMY as u8)]),
            Input::Context=>Some(vec![self.state]),
            Input::Prologue=>None,
            _=>Some(vec![0u8]),
        }
    }
}
}
