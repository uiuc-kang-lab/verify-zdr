use vstd::prelude::*;
use alloc::vec::Vec;
use crate::{bridge::{self,Live,Local,Published},composition::{self,Handler,Transport},effects::{self,Hash,Io},
    header::{self,Bytes,Header},noise_nk::{Channel,Primitives},nitro_client::Initiator,private_peer::{self,Delivery,PrivateWait}};

verus! {
// Public relay. Body is the output of a prior protected request seal. It is
// supplied only at this later step and is compared at the actual protected read.
pub fn relay<P:Primitives,N:Initiator,I:Io,O:Io,H:Handler>(live:Local<Live<P,N>,I,H>,h:Header,
    out:&mut O,owner:usize,body:Vec<u8>)->(r:Option<(Local<bridge::Awaiting<P,N,H>,I,H>,Published<P,N,H>)>)
    requires h.cursor(old(out).observed()),live.state().tied(live.owner()),live.handler().ready(),
    ensures r matches Some((waiting,v)) ==> v.authentic() && v.owner()==owner && live.owner()==owner
        && h.done()==4 && h.owner()==owner && h.size()==body.len() && v.base()==h.base()
        && v.call().request==body@ && v.call().before==live.handler() && v.call().after==waiting.handler()
        && v.call().live==live.state() && waiting.state().call()==v.call() && waiting.state().intact()
        && waiting.output()==live.output()+effects::frame(v.bytes())
        && waiting.input()==live.input()+effects::frame(body@)
        && final(out).observed()==v.base()+effects::frame(v.call().request),
{
    if live.locator()!=owner{return None;}
    let p=match header::forward(h,out,owner,body){Some(p)=>p,None=>return None};
    bridge::run_posted(live,p)
}

// First-use nonce, fixed empty AD, same algorithm. A reached ciphertext and key
// must satisfy the ordinary opening property for the actual sending plaintext.
pub open spec fn roundtrip<P:Primitives>(key:Bytes,plain:Bytes)->bool {
    P::open_model(key,0,Seq::empty(),P::seal_model(key,0,Seq::empty(),plain))==Some(plain)
}
pub open spec fn peers<P:Primitives,N:Initiator,H:Handler>(w:PrivateWait<P>,v:Published<P,N,H>)->bool {
    let t=v.call().live.channel();
    &&& w.owner()==v.owner() && w.cipher()==v.call().request
    &&& w.original().session()==t.session() && w.original().transcript()==t.transcript()
    &&& w.original().send_key()==t.receive_key() && w.endpoint().transport().receive_key()==t.send_key()
    &&& roundtrip::<P>(t.receive_key(),w.clear()) && roundtrip::<P>(t.send_key(),v.call().record)
}
pub open spec fn private_result<P:Primitives,N:Initiator,H:Handler>(w:PrivateWait<P>,v:Published<P,N,H>,d:Delivery)->bool {
    let c=v.call();
    &&& d.record()==c.record && d.status()==c.record[9]
    &&& exists|b:Bytes,k:crate::Completion| c.after.calls()==c.before.calls().push((w.clear().skip(9),b,k))
        && #[trigger] c.before.allowed(w.clear().skip(9),b,k)
        && composition::response_for(w.clear(),b,k,d.record(),c.live.limits().1 as usize)
}
// This private role receives only the ciphertext that run_posted made public.
// Success returns the actual opened record only after its digest-frame flush.
pub fn deliver<P:Primitives,N:Initiator,H:Handler,D:Hash,O:Io>(
    w:PrivateWait<P>,v:&Published<P,N,H>,out:&mut O)->(r:Option<Delivery>)
    requires w.valid(),v.authentic(),
    ensures r matches Some(d) ==> w.owner()==v.owner() && d.status()==d.record()[9]
        && final(out).observed()==old(out).observed()+effects::frame(D::digest(v.bytes())@)
        && (peers(w,*v) ==> private_result(w,*v,d)),
{
    let ghost c=v.call();let ghost t=c.live.channel();
    proof {
        if peers(w,*v){
            t.packet_operations(c.request,w.clear());
            t.packet_operations(c.response,c.record);w.original().packet_operations(c.request,w.clear());
            assert(t.incoming(c.request)==Some(w.clear()));
        }
    }
    let d=match private_peer::receive::<P,D,O>(w,v.locator(),v.ciphertext(),out){Some(d)=>d,None=>return None};
    proof {
        if peers(w,*v){
            w.endpoint().transport().packet_operations(c.response,d.record());
            assert(d.record()==c.record);
            assert(private_result(w,*v,d));
        }
    }
    Some(d)
}
}
