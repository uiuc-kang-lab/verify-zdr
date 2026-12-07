// Each channel projects the exact tuple shape of the generated packet game.
// The concrete group representation and counter encoding remain part of the
// game interpretation.
use query_driver::Input;
use vstd::prelude::*;

verus! {
pub struct Data {
    pub key:[u8;32], pub first:Seq<u8>, pub second:Seq<u8>, pub third:Seq<u8>,
    pub original:bool, pub counter:u64,
}
pub struct Buffers {
    pub key:[u8;32], pub first:Vec<u8>, pub second:Vec<u8>, pub third:Vec<u8>,
    pub original:bool, pub counter:u64,
}
pub enum Value {
    Unit, Prologue(Seq<u8>,Seq<u8>,Seq<u8>), Peer([u8;32],Seq<u8>),
    Send(Seq<u8>,bool,u64), Receive(u64,Seq<u8>),
}
pub enum Arguments {
    Unit, Prologue(Vec<u8>,Vec<u8>,Vec<u8>), Peer([u8;32],Vec<u8>),
    Send(Vec<u8>,bool,u64), Receive(u64,Vec<u8>),
}
impl Arguments {
    pub open spec fn value(&self)->Value {
        match self {
            Self::Unit=>Value::Unit,
            Self::Prologue(p,c,o)=>Value::Prologue(p@,c@,o@),
            Self::Peer(k,b)=>Value::Peer(*k,b@),
            Self::Send(b,original,n)=>Value::Send(b@,*original,*n),
            Self::Receive(n,b)=>Value::Receive(*n,b@),
        }
    }
}
pub open spec fn fields(ch:Input,d:Data)->Value {
    match ch {
        Input::Start|Input::Context|Input::InitiatorFirst=>Value::Unit,
        Input::Prologue=>Value::Prologue(d.first,d.second,d.third),
        Input::ResponderFlight|Input::InitiatorFinish=>Value::Peer(d.key,d.first),
        Input::InitiatorSend|Input::ResponderSend=>Value::Send(d.first,d.original,d.counter),
        Input::InitiatorReceive|Input::ResponderReceive=>Value::Receive(d.counter,d.first),
    }
}
impl Buffers {
    pub open spec fn data(&self)->Data {
        Data {key:self.key,first:self.first@,second:self.second@,third:self.third@,
            original:self.original,counter:self.counter}
    }
    pub fn select(self,ch:Input)->(args:Arguments)
        ensures args.value()==fields(ch,self.data()),
    {
        match ch {
            Input::Start|Input::Context|Input::InitiatorFirst=>Arguments::Unit,
            Input::Prologue=>Arguments::Prologue(self.first,self.second,self.third),
            Input::ResponderFlight|Input::InitiatorFinish=>Arguments::Peer(self.key,self.first),
            Input::InitiatorSend|Input::ResponderSend=>Arguments::Send(self.first,self.original,self.counter),
            Input::InitiatorReceive|Input::ResponderReceive=>Arguments::Receive(self.counter,self.first),
        }
    }
}
}
