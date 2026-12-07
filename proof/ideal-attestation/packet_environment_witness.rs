// An executable, fixed-arm test oracle. Its state interpretation is verified
// against the same invocation contract as the general port.
use super::{bytes, PacketOracle, PacketPort, Wire};
use super::arguments::Arguments;
use query_driver::{Address,Call,Input};
use vstd::prelude::*;

verus! {
pub struct Witness {
    bit:bool,
    pub seen:Vec<(Call,Address,Arguments)>,
}
impl Witness {
    pub fn new(bit:bool)->(w:Self)
        ensures w.state()==bit,w.invocations().len()==0,
    { Self {bit,seen:Vec::new()} }
}
impl PacketPort for Witness {
    type State=bool;
    closed spec fn state(&self)->bool {self.bit}
    closed spec fn invocations(&self)->Seq<Wire> {
        self.seen@.map(|_:int,v:(Call,Address,Arguments)| Wire {call:v.0,address:v.1,body:v.2.value()})
    }
    open spec fn game()->PacketOracle<bool,u64> {
        |bit:bool,p:Wire,_:u64| (bit,match p.call.channel {
            Input::Start=>Some(seq![bit as u8]),
            Input::InitiatorReceive|Input::ResponderReceive=>None,
            _=>Some(seq![33u8]),
        })
    }
    fn invoke(&mut self,call:Call,address:Address,args:Arguments,_coin:u64)->(out:Option<Vec<u8>>) {
        let ghost prior=self.invocations();
        let ghost packet=Wire {call,address,body:args.value()};
        self.seen.push((call,address,args));
        assert(self.invocations() =~= prior.push(packet));
        match call.channel {
            Input::Start=>Some(vec![self.bit as u8]),
            Input::InitiatorReceive|Input::ResponderReceive=>None,
            _=>Some(vec![33u8]),
        }
    }
}
}
