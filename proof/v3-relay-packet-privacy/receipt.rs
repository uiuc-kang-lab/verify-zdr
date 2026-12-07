//! A reached hash receipt depends on the already released response ciphertext.
use super::*;
#[cfg(verus_keep_ghost)]
use confined_boundary::composition::Transport;
use confined_boundary::{effects::Hash,noise_nk::{Channel,Primitives},packet_game as packet,records};
verus! {
pub open spec fn digest_frame<D:Hash>(response:Seq<u8>)->Seq<u8> {
    packet::packet_frame(D::digest(response.skip(4))@)
}
pub proof fn copied<D:Hash,P:Primitives>(link:r::Link,channel:Channel<P>,cipher:Seq<u8>,plain:Seq<u8>,
    id:Seq<u8>,maximum:usize,response:Seq<u8>,receipt:io::Flight)
    requires channel.incoming(cipher)==Some(plain),records::response_valid(plain,id,maximum),
        response==packet::packet_frame(cipher),
        receipt.wire==(packet::Export::Receipt{received:cipher}).observed::<D>(),
        io::frame(receipt.wire,receipt.source,receipt.read,receipt.sent),
    ensures receipt.wire==digest_frame::<D>(response),receipt.wire.len()==36,
        capture::calls(link,receipt)==r::bytes(link,receipt.source,
            digest_frame::<D>(response).take(receipt.read.len() as int),receipt.sent.len()),
{
    packet::receipt_export::<P,D>(channel,cipher,plain,id,maximum);
    assert(response.skip(4) =~= cipher);
    r::capture(link,receipt);
}
}
