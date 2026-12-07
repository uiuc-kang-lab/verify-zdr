use vstd::prelude::*;
use crate::{causal_record_authentication as auth, composition::Transport, effects::Emission,
            handshake::Endpoint, noise_nk::{Channel,Primitives}, traffic};
verus! {

/// The transport supplies the numerical key and sender role. The caller's
/// session identifier associates the occurrence with its enclosing runtime.
pub open spec fn seal_row<P:Primitives>(session:nat,event:Emission<Channel<P>>)->auth::Event
    recommends event is Encrypted,
{
    let sender=event->Encrypted_before;
    auth::Event{label:auth::Label{session,to_service:sender.endpoint()==Endpoint::Client},
        ctx:auth::first(sender.send_key()),
        action:auth::Action::Seal{plain:event->Encrypted_plaintext,cipher:event->Encrypted_ciphertext}}
}
pub proof fn emitted<M:auth::OtherDomain,P:Primitives>(session:nat,event:Emission<Channel<P>>)
    requires event is Encrypted,event.permitted(),event->Encrypted_before.send_key().len()==32,
        traffic::admitted(event->Encrypted_before.endpoint(),event->Encrypted_plaintext.len()),
        traffic::sending(event->Encrypted_before),
    ensures auth::genuine::<M>(seal_row(session,event)),
        seal_row(session,event).action->Seal_cipher==event.bytes(),
{
    event->Encrypted_before.packet_operations(event->Encrypted_ciphertext,event->Encrypted_plaintext);
}
pub open spec fn open_row<P:Primitives>(session:nat,receiver:Channel<P>,cipher:Seq<u8>)->auth::Event {
    auth::Event{label:auth::Label{session,to_service:receiver.endpoint()==Endpoint::Server},
        ctx:auth::first(receiver.receive_key()),action:auth::Action::Open{cipher,answer:receiver.incoming(cipher)}}
}
pub proof fn opened<M:auth::OtherDomain,P:Primitives>(session:nat,receiver:Channel<P>,cipher:Seq<u8>)
    requires receiver.receive_key().len()==32,traffic::receiving(receiver,cipher),
    ensures auth::genuine::<M>(open_row(session,receiver,cipher)),
        auth::accepted_first(open_row(session,receiver,cipher)) <==> receiver.incoming(cipher) is Some,
{
    receiver.packet_operations(cipher,Seq::empty());
}
}
