// Independent receiving end for the native fixture. Decode only the addressed
// port and its borrowed input tuple. The erased stamp is unavailable here.
use super::*;
use issued_inputs::{Cursor,Fields,Port,Submission};
use query_driver::{Address,Input};

fn local(index:u128)->usize {
    usize::try_from(index.checked_sub(1).unwrap()).unwrap()
}

pub(super) fn arguments(input:&Submission<'_>)->(Call,Payload) {
        let (context,session)=match (input.address,input.port) {
            (Address::Root,Input::Start)=>(0,0),
            (Address::Context(i),Input::Context)=>(local(i),0),
            (Address::Session(i,j),Input::InitiatorFirst|Input::InitiatorFinish|Input::ResponderFlight)=>(local(i),local(j)),
            (Address::Message(i,j,1),Input::ResponderReceive|Input::ResponderSend|Input::InitiatorSend|Input::InitiatorReceive)=>(local(i),local(j)),
            _=>panic!("replica does not serve this operation"),
        };
        let arg=match (input.port,input.fields) {
            (Input::Start,Fields::Unit)=>Payload::Start,
            (Input::InitiatorFirst,Fields::Unit)=>Payload::First,
            (Input::Context,Fields::Issue(cursor,ch))=>{
                let previous=match cursor {Cursor::Genesis=>None,Cursor::NextResponder(i)=>Some(local(i))};
                Payload::Issue(previous,*ch)
            },
            (ch @ (Input::ResponderFlight|Input::InitiatorFinish),Fields::Peer(point,tag))=>{
                assert_eq!((point.len(),tag.len()),(32,16));
                let flight=[point,tag].concat().try_into().unwrap();
                if ch==Input::ResponderFlight {Payload::Peer(flight)} else {Payload::Finish(flight)}
            },
            (Input::InitiatorSend,Fields::Send(msg,keep,0))=>Payload::Request(msg.to_vec(),keep),
            (Input::ResponderSend,Fields::Send(msg,keep,0))=>Payload::Response(msg.to_vec(),keep),
            (Input::ResponderReceive,Fields::Receive(0,ct))=>Payload::Receive(ct.to_vec()),
            (Input::InitiatorReceive,Fields::Receive(0,ct))=>Payload::Deliver(ct.to_vec()),
            _=>panic!("unexpected game input tuple"),
        };
        (Call{channel:input.port,context,session},arg)
}
impl Port for Game {
    fn submit(&mut self,input:Submission<'_>)->Answer {
        let (at,arg)=arguments(&input);
        self.call(at,&arg)
    }
}
